/-
Copyright 2026 Daniel Borkhus. Licensed under the Apache License, Version 2.0 (see LICENSE).

Ported from borkchop/weak-eth-bridge@676307b, WeakETHBridge.lean. It uses the polynomial-time
toolkit `Groundwork` and the theorem `CountKSat.exists_tmW` from anthropics/formal-math
(commit 487d55985d80f85f6b749248c513ec43eae38336, directory eth/), Copyright Anthropic, PBC,
licensed under the Apache License, Version 2.0, vendored under vendor/.
-/
module

public import WeakETHBridge.Compose
import all Batteries.Data.List.Basic

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Stage C2a: the re-encoding as a function, and its properties -/

namespace WeakETHBridge.Chunks

private theorem go_spec {α : Type*} (n : ℕ) : ∀ (xs : List α) (a : Array α) (b : Array (List α)),
    1 ≤ a.size → a.size ≤ n → (∀ c ∈ b.toList, 1 ≤ c.length ∧ c.length ≤ n) →
    (List.toChunks.go n xs a b).flatten = b.toList.flatten ++ a.toList ++ xs ∧
      ∀ c ∈ List.toChunks.go n xs a b, 1 ≤ c.length ∧ c.length ≤ n := by
  intro xs
  induction xs with
  | nil =>
    intro a b h1 h2 hb
    simp only [List.toChunks.go, Array.toList_push, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_singleton]
    refine ⟨trivial, fun c hc => ?_⟩
    rcases hc with hc | rfl
    · exact hb c hc
    · simp only [Array.length_toList]; exact ⟨h1, h2⟩
  | cons x xs ih =>
    intro a b h1 h2 hb
    simp only [List.toChunks.go]
    split
    · next h =>
      have hs : a.size = n := by simpa using h
      obtain ⟨e, he⟩ := ih ((Array.mkEmpty n).push x) (b.push a.toList) (by simp) (by simp; omega)
        (by
          intro c hc
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hb c hc
          · simp only [Array.length_toList]; exact ⟨h1, h2⟩)
      refine ⟨?_, he⟩
      rw [e]; simp
    · next h =>
      have hs : a.size ≠ n := by simpa using h
      obtain ⟨e, he⟩ := ih (a.push x) b (by simp) (by simp; omega) hb
      refine ⟨?_, he⟩
      rw [e]; simp

theorem toChunks_spec {α : Type*} (n : ℕ) (hn : 0 < n) (xs : List α) :
    (xs.toChunks n).flatten = xs ∧ ∀ c ∈ xs.toChunks n, 1 ≤ c.length ∧ c.length ≤ n := by
  cases xs with
  | nil => simp [List.toChunks]
  | cons x xs =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e, he⟩ := go_spec (k + 1) xs #[x] #[] (by simp) (by simp) (by simp)
    refine ⟨?_, he⟩
    show (List.toChunks.go (k + 1) xs #[x] #[]).flatten = _
    rw [e]; simp

end WeakETHBridge.Chunks

namespace WeakETHBridge.ReEnc

open OMA.S_weak_exponential_time_hypothesis OAI.Algorithms.SubexponentialSAT
open OAI.Computability.MultitapeWeakETH

/-- Occurring variable indices, sorted, without repetition. -/
def vars (F : List (List Lit)) : List ℕ := ((F.flatten.map Prod.snd).toFinset).sort (· ≤ ·)

theorem vars_nodup (F : List (List Lit)) : (vars F).Nodup := Finset.sort_nodup _ _

theorem mem_vars {F : List (List Lit)} {i : ℕ} : i ∈ vars F ↔ ∃ C ∈ F, ∃ l ∈ C, l.2 = i := by
  simp [vars, List.mem_flatten]

/-- The new name of an occurring variable. -/
def ren (F : List (List Lit)) (i : ℕ) (h : i ∈ vars F) : Fin (vars F).length :=
  ⟨(vars F).idxOf i, List.idxOf_lt_length_iff.2 h⟩

theorem ren_get (F : List (List Lit)) (i : ℕ) (h : i ∈ vars F) :
    (vars F).get (ren F i h) = i := by
  simp [ren, List.get_eq_getElem, List.getElem_idxOf]

/-- A clause after renaming. -/
def clause (F : List (List Lit)) (C : List Lit) (hC : C ∈ F) : SAT.Clause (Fin (vars F).length) :=
  (C.attach.map fun l => (⟨ren F l.1.2 (mem_vars.2 ⟨C, hC, l.1, l.2, rfl⟩), l.1.1⟩ :
    SAT.Literal (Fin (vars F).length))).toFinset

/-- The renamed formula. -/
def cnf (F : List (List Lit)) : SAT.CNF (Fin (vars F).length) :=
  (F.attach.map fun C => clause F C.1 C.2).toFinset

theorem mem_clause {F : List (List Lit)} {C : List Lit} {hC : C ∈ F}
    {x : SAT.Literal (Fin (vars F).length)} :
    x ∈ clause F C hC ↔ ∃ (l : Lit) (hl : l ∈ C),
      x = ⟨ren F l.2 (mem_vars.2 ⟨C, hC, l, hl, rfl⟩), l.1⟩ := by
  simp only [clause, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩

theorem mem_cnf {F : List (List Lit)} {D : SAT.Clause (Fin (vars F).length)} :
    D ∈ cnf F ↔ ∃ (C : List Lit) (hC : C ∈ F), D = clause F C hC := by
  simp only [cnf, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨C, hC, rfl⟩; exact ⟨C, hC, rfl⟩
  · rintro ⟨C, hC, rfl⟩; exact ⟨C, hC, rfl⟩

/-- Renaming preserves satisfiability. -/
theorem sat_iff (F : List (List Lit)) :
    (∃ a : ℕ → Bool, ∀ C ∈ F, ∃ l ∈ C, a l.2 = l.1) ↔ SAT.Satisfiable (cnf F) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a ((vars F).get j), ?_⟩
    unfold SAT.CNF.eval
    rw [decide_eq_true_iff]
    intro D hD
    unfold SAT.Clause.eval
    rw [decide_eq_true_iff]
    obtain ⟨C, hC, rfl⟩ := mem_cnf.1 hD
    obtain ⟨l, hl, hal⟩ := ha C hC
    refine ⟨_, mem_clause.2 ⟨l, hl, rfl⟩, ?_⟩
    have hg := ren_get F l.2 (mem_vars.2 ⟨C, hC, l, hl, rfl⟩)
    rw [List.get_eq_getElem] at hg
    simp [SAT.Literal.eval, hg, hal]
  · rintro ⟨a', ha'⟩
    refine ⟨fun i => if h : i ∈ vars F then a' (ren F i h) else false, fun C hC => ?_⟩
    unfold SAT.CNF.eval at ha'
    rw [decide_eq_true_iff] at ha'
    have h1 := ha' _ (mem_cnf.2 ⟨C, hC, rfl⟩)
    unfold SAT.Clause.eval at h1
    rw [decide_eq_true_iff] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    obtain ⟨l, hl, rfl⟩ := mem_clause.1 hx
    refine ⟨l, hl, ?_⟩
    have hm : l.2 ∈ vars F := mem_vars.2 ⟨C, hC, l, hl, rfl⟩
    simp only [dif_pos hm]
    simpa [SAT.Literal.eval] using hxe

theorem readUnary_len : ∀ (x : List Bool) (w : ℕ) (rest : List Bool),
    readUnary x = some (w, rest) → w + 1 + rest.length = x.length
  | [], _, _, h => by simp [readUnary] at h
  | false :: l, w, rest, h => by
    simp only [readUnary, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp; omega
  | true :: l, w, rest, h => by
    simp only [readUnary, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨w', r', h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have := readUnary_len l w' r' h1
    simp; omega

theorem length_le_flatten {α : Type*} (L : List (List α)) (h : ∀ c ∈ L, 1 ≤ c.length) :
    L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    have := h c (by simp); have := ih (fun d hd => h d (by simp [hd])); omega

/-- What a successful decode looks like: clauses of at most 3 literals, fewer literals than bits. -/
theorem decode_facts {x : List Bool} {F : List (List Lit)} (h : decode3CNF x = some F) :
    (∀ C ∈ F, 1 ≤ C.length ∧ C.length ≤ 3) ∧ F.flatten.length + 1 ≤ x.length := by
  unfold decode3CNF at h
  rcases hr : readUnary x with _ | ⟨w, rest⟩
  · simp [hr] at h
  have hlen := readUnary_len x w rest hr
  simp only [hr] at h
  dsimp only [bind, Option.bind] at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    subst h
    set lits : List Lit := (rest.toChunks (w + 1)).map fun c => (c.headD false, bitsToNat c.tail)
    obtain ⟨hf3, hl3⟩ := Chunks.toChunks_spec 3 (by norm_num) lits
    obtain ⟨hfr, hlr⟩ := Chunks.toChunks_spec (w + 1) (by omega) rest
    refine ⟨fun C hC => hl3 C hC, ?_⟩
    rw [hf3]
    have : lits.length ≤ rest.length := by
      simp only [lits, List.length_map]
      calc (rest.toChunks (w + 1)).length ≤ (rest.toChunks (w + 1)).flatten.length :=
            length_le_flatten _ (fun c hc => (hlr c hc).1)
        _ = rest.length := by rw [hfr]
    omega
  · simp only [Option.some.injEq] at h
    subst h; simp; omega

/-! ## Sizes -/

open Encoding

theorem card_clause_le (F : List (List Lit)) (C : List Lit) (hC : C ∈ F) :
    (clause F C hC).card ≤ C.length := by
  unfold clause
  exact (List.toFinset_card_le _).trans (by simp)

theorem width (F : List (List Lit)) (h : ∀ C ∈ F, C.length ≤ 3) : SAT.WidthAtMost 3 (cnf F) := by
  intro D hD
  obtain ⟨C, hC, rfl⟩ := mem_cnf.1 hD
  exact (card_clause_le F C hC).trans (h C hC)

theorem vars_length_le (F : List (List Lit)) : (vars F).length ≤ F.flatten.length := by
  unfold vars
  rw [Finset.length_sort]
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  simp [List.length_flatten, Function.comp_def]

theorem frame_length (xs : List Bool) : (frame xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [frame, List.foldr_cons] at ih ⊢; simp [ih]; omega

theorem encodeList_length {α : Type*} (enc : α → List Bool) (xs : List α) :
    (encodeList enc xs).length = 1 + (xs.map fun x => 2 * (enc x).length + 2).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [encodeList, List.length_cons, List.length_append, frame_length, ih, List.map_cons,
      List.sum_cons]
    omega

theorem sum_double (C : List ℕ) :
    (C.map fun q => 4 * q + 8).sum = 2 * (C.map fun q => 2 * q + 4).sum := by
  induction C with
  | nil => rfl
  | cons a C ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem clause_enc_length (C : List ℕ) :
    2 * (encodeList encodeNat C).length + 2 = 4 + (C.map fun q => 4 * q + 8).sum := by
  rw [encodeList_length, sum_double]
  have : (C.map fun x => 2 * (encodeNat x).length + 2) = C.map fun q => 2 * q + 4 := by
    congr 1; funext q; simp [encodeNat]; omega
  rw [this]; omega

/-- The encoded length (the identity is also in sturdy4days' review of PR #167973). -/
theorem encodeCNF_length {v : ℕ} (G : SAT.CNF (Fin v)) : (encodeCNF G).length =
    v + 2 + ((cnfNumbers G).map fun C => 4 + (C.map fun q => 4 * q + 8).sum).sum := by
  have hb : ∀ L : List (List ℕ), (encodeList (encodeList encodeNat) L).length =
      1 + (L.map fun C => 4 + (C.map fun q => 4 * q + 8).sum).sum := by
    intro L; rw [encodeList_length]; congr 2; exact List.map_congr_left (fun C _ => clause_enc_length C)
  simp only [encodeCNF, encodeCNFBody, List.length_append, hb, encodeNat, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem sum_toFinset_le {α : Type*} [DecidableEq α] (l : List α) (g : α → ℕ) :
    l.toFinset.sum g ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]; exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert ha]; exact Nat.add_le_add_left ih _

theorem sum_image_le {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (g : α → β)
    (f : β → ℕ) : (s.image g).sum f ≤ s.sum (fun x => f (g x)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hg : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hg]; exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hg]; exact Nat.add_le_add_left ih _

theorem sum_sort {α : Type*} [DecidableEq α] [LinearOrder α] (s : Finset α) (f : α → ℕ) :
    ((s.sort (· ≤ ·)).map f).sum = s.sum f := by
  rw [← List.sum_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem clause_sum_le {v : ℕ} (D : SAT.Clause (Fin v)) :
    ((clauseNumbers D).map fun q => 4 * q + 8).sum ≤ D.card * (8 * v + 4) := by
  unfold clauseNumbers
  rw [sum_sort]
  refine (sum_image_le D literalCode (fun q => 4 * q + 8)).trans ?_
  refine (Finset.sum_le_card_nsmul D _ (8 * v + 4) ?_).trans (by simp)
  intro l _
  have := l.variable.isLt
  simp only [literalCode]
  split <;> omega

theorem cnf_sum_le {v : ℕ} (G : SAT.CNF (Fin v)) :
    ((cnfNumbers G).map fun C => 4 + (C.map fun q => 4 * q + 8).sum).sum ≤
      G.sum (fun D => 4 + D.card * (8 * v + 4)) := by
  unfold cnfNumbers
  rw [sum_sort]
  refine (sum_image_le G clauseNumbers _).trans ?_
  exact Finset.sum_le_sum (fun D _ => by have := clause_sum_le D; omega)

theorem sum_clause_terms (F : List (List Lit)) (k : ℕ) :
    (F.map fun C => 4 + C.length * k).sum = 4 * F.length + F.flatten.length * k := by
  induction F with
  | nil => simp
  | cons C F ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      List.length_cons, ih]; ring

theorem cnf_length_le (F : List (List Lit)) (h : ∀ C ∈ F, 1 ≤ C.length) :
    (encodeCNF (cnf F)).length ≤ 8 * F.flatten.length ^ 2 + 9 * F.flatten.length + 2 := by
  set n := F.flatten.length
  set v := (vars F).length
  have hv : v ≤ n := vars_length_le F
  rw [encodeCNF_length]
  have h1 := cnf_sum_le (cnf F)
  have h2 : (cnf F).sum (fun D => 4 + D.card * (8 * v + 4)) ≤
      ((F.attach.map fun C => clause F C.1 C.2).map fun D => 4 + D.card * (8 * v + 4)).sum :=
    sum_toFinset_le _ _
  have h3 : ((F.attach.map fun C => clause F C.1 C.2).map fun D => 4 + D.card * (8 * v + 4)).sum ≤
      (F.map fun C => 4 + C.length * (8 * v + 4)).sum := by
    rw [List.map_map]
    calc ((F.attach.map ((fun D => 4 + D.card * (8 * v + 4)) ∘ fun C => clause F C.1 C.2))).sum
        ≤ (F.attach.map fun C => 4 + C.1.length * (8 * v + 4)).sum := by
          apply List.sum_le_sum
          intro C _
          have := card_clause_le F C.1 C.2
          simp only [Function.comp]
          have := Nat.mul_le_mul_right (8 * v + 4) this
          omega
      _ = (F.map fun C => 4 + C.length * (8 * v + 4)).sum := by
          congr 1
          exact List.map_attach_eq_pmap.trans (by simp)
  have h4 : (F.map fun C => 4 + C.length * (8 * v + 4)).sum = 4 * F.length + n * (8 * v + 4) :=
    sum_clause_terms F (8 * v + 4)
  have h5 : F.length ≤ n := length_le_flatten F h
  have h6 : n * (8 * v + 4) ≤ n * (8 * n + 4) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-! ## The re-encoding -/

/-- The fixed unsatisfiable formula used for malformed inputs: one empty clause, no variables. -/
def bad : SAT.CNF (Fin 0) := {∅}

theorem bad_unsat : ¬ SAT.Satisfiable bad := by
  rintro ⟨a, ha⟩
  unfold SAT.CNF.eval at ha
  rw [decide_eq_true_iff] at ha
  have h := ha ∅ (Finset.mem_singleton_self _)
  unfold SAT.Clause.eval at h
  rw [decide_eq_true_iff] at h
  simp at h

theorem bad_width : SAT.WidthAtMost 3 bad := by
  intro C hC; rw [Finset.mem_singleton.1 hC]; simp

/-- The formula a site input is re-encoded as. -/
def out (x : List Bool) : Σ v, SAT.CNF (Fin v) :=
  match decode3CNF x with
  | none => ⟨0, bad⟩
  | some F => ⟨(vars F).length, cnf F⟩

/-- **The re-encoding**: site input ↦ OpenAI encoding of the renamed formula. -/
def reenc (x : List Bool) : List Bool := encodeCNF (out x).2

theorem out_answer (x : List Bool) : satAnswer (out x).1 (out x).2 = threeSATDec x := by
  unfold satAnswer threeSATDec
  rw [decide_eq_decide]
  unfold out ThreeSAT
  rcases h : decode3CNF x with _ | F
  · simp only
    constructor
    · intro hs; exact absurd hs bad_unsat
    · rintro ⟨F, hF, -⟩; cases hF
  · simp only [Option.some.injEq]
    rw [← sat_iff]
    constructor
    · intro hs; exact ⟨F, rfl, hs⟩
    · rintro ⟨F', rfl, hs⟩; exact hs

theorem out_width (x : List Bool) : SAT.WidthAtMost 3 (out x).2 := by
  unfold out
  rcases h : decode3CNF x with _ | F
  · exact bad_width
  · exact width F (fun C hC => ((decode_facts h).1 C hC).2)

theorem out_vars (x : List Bool) : (out x).1 ≤ x.length := by
  unfold out
  rcases h : decode3CNF x with _ | F
  · exact Nat.zero_le _
  · have := (decode_facts h).2; have := vars_length_le F; simp only; omega

theorem bad_length : (encodeCNF bad).length = 6 := by
  rw [encodeCNF_length]
  have : cnfNumbers bad = [[]] := by
    simp [cnfNumbers, bad, clauseNumbers]
  rw [this]; rfl

theorem reenc_length (x : List Bool) (hx : x ≠ []) : (reenc x).length ≤ (x.length + 1) ^ 3 := by
  have hL : 1 ≤ x.length := List.length_pos_iff.2 hx
  unfold reenc out
  rcases h : decode3CNF x with _ | F
  · simp only; rw [bad_length]
    have : 2 ^ 3 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  · simp only
    obtain ⟨hc, hn⟩ := decode_facts h
    refine (cnf_length_le F (fun C hC => (hc C hC).1)).trans ?_
    set n := F.flatten.length
    have h1 : (n + 2) ^ 3 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : 8 * n ^ 2 + 9 * n + 2 ≤ (n + 2) ^ 3 := by
      rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · interval_cases n <;> norm_num
      · have := Nat.mul_le_mul_left (n * n) hn2
        nlinarith
    omega

theorem reenc_nil : reenc [] = encodeCNF bad := by
  unfold reenc out; rfl

end WeakETHBridge.ReEnc

/-! # Stage C2b: only the computability of `reenc` remains -/

namespace WeakETHBridge

open OMA.S_weak_exponential_time_hypothesis OAI.DepthThreeLowerBound
open OAI.Algorithms.SubexponentialSAT OAI.Computability.MultitapeWeakETH
open Computability Turing

/-- **Re-encoder hypothesis.** The explicit function `ReEnc.reenc` (site 3-CNF encoding ↦ OpenAI's
`encodeCNF` of the renamed formula; malformed inputs ↦ a fixed unsatisfiable formula) is computable by a
Mathlib `TM2` machine in polynomial time. -/
def ReencoderHypothesis : Prop :=
  ∃ (R : TM2ComputableInTime (id : List Bool → List Bool) (id : List Bool → List Bool) ReEnc.reenc)
    (c d : ℕ), ∀ n, R.time n ≤ c * (n + 1) ^ d

theorem halt_unique {M : FiniteMultiTapeMachine} {x : M.Cfg} {k k' : ℕ} {c c' : M.Cfg}
    (h : runSteps M.step k (some x) = some c) (hc : M.step c = none)
    (h' : runSteps M.step k' (some x) = some c') (hc' : M.step c' = none) : k = k' := by
  have key : ∀ {k k' : ℕ} {c c' : M.Cfg}, runSteps M.step k (some x) = some c → M.step c = none →
      runSteps M.step k' (some x) = some c' → k' ≤ k := by
    intro k k' c c' h hc h'
    by_contra hlt
    push_neg at hlt
    obtain ⟨j, rfl⟩ : ∃ j, k' = j + (k + 1) := ⟨k' - (k + 1), by omega⟩
    have : runSteps M.step (j + (k + 1)) (some x) = none := by
      unfold runSteps at h ⊢
      rw [Function.iterate_add_apply, Function.iterate_succ_apply', h]
      simp only [Option.bind_some, hc]
      exact Sim.runSteps_none j
    rw [this] at h'; cases h'
  exact le_antisymm (key h' hc' h) (key h hc h')

/-- **Stage C2b.** The re-encoder hypothesis implies the simulation hypothesis of Stage A:
compose the re-encoder with the Stage B simulator `Sim.tm M`, input by input (`Compose.compose`). -/
theorem simulationHypothesis_of_reencoder (hR : ReencoderHypothesis) : SimulationHypothesis := by
  classical
  obtain ⟨R, c, d, hRt⟩ := hR
  intro M
  haveI : Inhabited ((Sim.tm M).Γ (Sim.tm M).k₀) := ⟨(false : Bool)⟩
  let P : ℕ → Prop := fun k => ∃ cf, runSteps M.step k
    (some (M.init (Encoding.encodeCNF ReEnc.bad))) = some cf ∧ M.step cf = none
  let tb : ℕ := if h : ∃ k, P k then Nat.find h else 0
  let K := 2 * Fintype.card M.K + 4
  refine ⟨3 * K + c + K * (tb + 7) + 18, 3 + d, fun T hT hM => ?_⟩
  let timeF : ℕ → ℕ := fun L => K * (T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1) + 2 * (L + 1) ^ 3 + 2 +
    R.time L + K * (tb + 7) + 14
  have run : ∀ x : List Bool, Nonempty (TM2OutputsInTime
      (Compose.tm R.tm (Sim.tm M) R.outputAlphabet) (List.map R.inputAlphabet.invFun x)
      (some [threeSATDec x]) (timeF x.length)) := by
    intro x
    obtain ⟨t, ht, k, hk, cf, hr, hn, hacc⟩ := hM (ReEnc.out x).1 (ReEnc.out x).2 (ReEnc.out_width x)
    have hk' : MultiTapeHaltsIn M (ReEnc.reenc x) (satAnswer (ReEnc.out x).1 (ReEnc.out x).2) k :=
      ⟨k, le_rfl, cf, hr, hn, hacc⟩
    obtain ⟨hB⟩ := Sim.simulate M _ _ k hk'
    have hA := R.outputsFun x
    simp only [id] at hA
    have hmap : (List.map R.outputAlphabet.invFun (ReEnc.reenc x)).map R.outputAlphabet =
        ReEnc.reenc x := by
      simp [List.map_map, Function.comp_def]
    rw [← hmap] at hB
    obtain ⟨hc⟩ := Compose.compose (A := R.tm) (B := Sim.tm M) (fun g => (R.outputAlphabet g : Bool))
      (List.map R.inputAlphabet.invFun x) (List.map R.outputAlphabet.invFun (ReEnc.reenc x))
      [satAnswer (ReEnc.out x).1 (ReEnc.out x).2] (R.time x.length) _ hA hB
    rw [ReEnc.out_answer] at hc
    refine Compose.outputsInTime_mono hc ?_
    simp only [List.length_map, timeF]
    by_cases hx : x = []
    · subst hx
      have hlen : (ReEnc.reenc []).length = 6 := by rw [ReEnc.reenc_nil, ReEnc.bad_length]
      have hP : P k := ⟨cf, by rw [← ReEnc.reenc_nil]; exact hr, hn⟩
      have hex : ∃ k, P k := ⟨k, hP⟩
      have hkt : k = tb := by
        simp only [tb, dif_pos hex]
        obtain ⟨cf', h1, h2⟩ := Nat.find_spec hex
        exact halt_unique (by rw [← ReEnc.reenc_nil]; exact hr) hn h1 h2 |>.trans rfl
      rw [hlen, ← hkt]
      simp only [List.length_nil]
      have : (2 * Fintype.card M.K + 4) * (k + 6 + 1) = K * (k + 7) := by simp only [K]
      omega
    · have hlen := ReEnc.reenc_length x hx
      have hv := ReEnc.out_vars x
      have hkT : k ≤ T x.length ((x.length + 1) ^ 3) :=
        hk.trans (ht.trans (hT _ _ _ _ hv hlen))
      have : (2 * Fintype.card M.K + 4) * (k + (ReEnc.reenc x).length + 1) ≤
          K * (T x.length ((x.length + 1) ^ 3) + (x.length + 1) ^ 3 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  refine ⟨⟨⟨Compose.tm R.tm (Sim.tm M) R.outputAlphabet, R.inputAlphabet, Equiv.refl Bool⟩,
    timeF, fun x => Classical.choice (run x)⟩, fun L => ?_⟩
  -- the polynomial bound
  show (timeF L : ℕ) ≤ (3 * K + c + K * (tb + 7) + 18) * (T L ((L + 1) ^ 3) + L + 1) ^ (3 + d)
  set X := T L ((L + 1) ^ 3) + L + 1 with hX
  set Y := X ^ (3 + d) with hY
  have hX1 : 1 ≤ X := by omega
  have hX3 : X ^ 3 ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hXd : X ^ d ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hXX : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
  have hL3 : (L + 1) ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hLd : (L + 1) ^ d ≤ X ^ d := Nat.pow_le_pow_left (by omega) d
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ hX1
  have A1 : K * (T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1) ≤ 3 * (K * Y) := by
    have : T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1 ≤ 3 * Y := by omega
    calc K * (T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1) ≤ K * (3 * Y) := Nat.mul_le_mul_left _ this
      _ = 3 * (K * Y) := by ring
  have A2 : R.time L ≤ c * Y :=
    (hRt L).trans (Nat.mul_le_mul_left _ (hLd.trans hXd))
  have A3 : K * (tb + 7) ≤ K * (tb + 7) * Y := Nat.le_mul_of_pos_right _ hY1
  have E : (3 * K + c + K * (tb + 7) + 18) * Y = 3 * (K * Y) + c * Y + K * (tb + 7) * Y + 18 * Y := by
    ring
  rw [E]
  simp only [timeF]
  omega

/-- **The bridge after Stage C2b**: only the re-encoder's polynomial-time computability is assumed. -/
theorem siteWeakETH_implies_openAI_WeakETH'' (hR : ReencoderHypothesis) : SiteWeakETH → WeakETH :=
  siteWeakETH_implies_openAI_WeakETH_of_sim (simulationHypothesis_of_reencoder hR)


end WeakETHBridge

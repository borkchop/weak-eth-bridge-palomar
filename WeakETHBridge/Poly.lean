/-
Copyright 2026 Daniel Borkhus. Licensed under the Apache License, Version 2.0 (see LICENSE).

Ported from borkchop/weak-eth-bridge@676307b, WeakETHBridge.lean. It uses the polynomial-time
toolkit `Groundwork` and the theorem `CountKSat.exists_tmW` from anthropics/formal-math
(commit 487d55985d80f85f6b749248c513ec43eae38336, directory eth/), Copyright Anthropic, PBC,
licensed under the Apache License, Version 2.0, vendored under vendor/.
-/
module

public import WeakETHBridge.ReEnc
import all Batteries.Data.List.Basic

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Stage C2c (part 1): the re-encoder's pieces in polynomial time -/

namespace WeakETHBridge.Poly

open Groundwork Groundwork.PolyT OMA.S_weak_exponential_time_hypothesis

set_option autoImplicit false

/-- `readUnary` without recursion. -/
def readUnary' (x : List Bool) : Option (ℕ × List Bool) :=
  if (x.dropWhile (· = true)).isEmpty then none
  else some ((x.takeWhile (· = true)).length, (x.dropWhile (· = true)).tail)

theorem readUnary_eq (x : List Bool) : readUnary x = readUnary' x := by
  induction x with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [readUnary, readUnary']
    · simp only [readUnary, ih, readUnary']
      split <;> simp_all

theorem polyT_readUnary : PolyT readUnary := by
  refine PolyT.congr (f := readUnary') ?_ (fun x => (readUnary_eq x).symm)
  unfold readUnary'
  fun_prop

theorem bval_append_single (r : List Bool) (b : Bool) :
    bval (r ++ [b]) = bval r + b.toNat * 2 ^ r.length := by
  induction r with
  | nil => cases b <;> rfl
  | cons c r ih => rw [List.cons_append, bval_cons, bval_cons, ih, List.length_cons, pow_succ]; ring

theorem bitsToNat_foldl (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) acc = bval bs.reverse + acc * 2 ^ bs.length := by
  induction bs generalizing acc with
  | nil => simp [bval]
  | cons b bs ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, bval_append_single, List.length_reverse,
      List.length_cons, pow_succ]
    cases b <;> simp <;> ring

theorem polyT_bitsToNat : PolyT bitsToNat := by
  refine PolyT.congr (f := fun bs => bval bs.reverse) (by fun_prop) (fun bs => ?_)
  unfold bitsToNat; rw [bitsToNat_foldl]; simp

/-- Splitting into blocks of `m`, without arrays. -/
def chunkL {α : Type} (m : ℕ) (l : List α) : List (List α) :=
  (List.range ((l.length + m - 1) / m)).map fun i => (l.drop (i * m)).take m

theorem chunkL_single {α : Type} (m : ℕ) (a : List α) (h1 : 1 ≤ a.length) (h2 : a.length ≤ m) :
    chunkL m a = [a] := by
  unfold chunkL
  have : (a.length + m - 1) / m = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [this]; simp [List.take_of_length_le h2]

theorem chunkL_cons {α : Type} (m : ℕ) (a r : List α) (ha : a.length = m) (hm : 0 < m) :
    chunkL m (a ++ r) = a :: chunkL m r := by
  unfold chunkL
  have hk : (a.length + r.length + m - 1) / m = (r.length + m - 1) / m + 1 := by
    rw [ha]
    have : m + r.length + m - 1 = (r.length + m - 1) + m * 1 := by omega
    rw [this, Nat.add_mul_div_left _ _ hm]
  rw [List.length_append, hk, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [← ha]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← ha, List.drop_left]

private theorem go_eq {α : Type} (m : ℕ) (hm : 0 < m) : ∀ (xs : List α) (a : Array α) (b : Array (List α)),
    1 ≤ a.size → a.size ≤ m →
    List.toChunks.go m xs a b = b.toList ++ chunkL m (a.toList ++ xs) := by
  intro xs
  induction xs with
  | nil =>
    intro a b h1 h2
    simp only [List.toChunks.go, Array.toList_push, List.append_nil]
    rw [chunkL_single m a.toList (by simpa using h1) (by simpa using h2)]
  | cons x xs ih =>
    intro a b h1 h2
    simp only [List.toChunks.go]
    split
    · next h =>
      have hs : a.size = m := by simpa using h
      rw [ih _ _ (by simp) (by simp; omega)]
      have : a.toList ++ x :: xs = a.toList ++ ([x] ++ xs) := rfl
      rw [this, chunkL_cons m a.toList _ (by simpa using hs) hm]
      simp
    · next h =>
      have hne : a.size ≠ m := by simpa using h
      have hlt : a.size < m := by omega
      rw [ih _ _ (by simp) (by simpa using hlt)]
      simp

theorem toChunks_eq {α : Type} (m : ℕ) (hm : 0 < m) (l : List α) : l.toChunks m = chunkL m l := by
  cases l with
  | nil =>
    simp [List.toChunks, chunkL, hm]
  | cons x xs =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    show List.toChunks.go (k + 1) xs #[x] #[] = _
    rw [go_eq (k + 1) hm xs #[x] #[] (by simp) (by simp)]
    simp

theorem chunk_count_le (n m : ℕ) : (n + m - 1) / m ≤ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  apply Nat.div_le_of_le_mul
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  have : 0 ≤ a * b := Nat.zero_le _
  ring_nf; omega

@[fun_prop] theorem polyT_chunkL {α β : Type} [Enc α] [Enc β] {m : α → ℕ} {l : α → List β} (hm : PolyT m)
    (hl : PolyT l) : PolyT (fun x => chunkL (m x) (l x)) := by
  unfold chunkL
  have hk : Unary (fun x => ((l x).length + m x - 1) / m x) :=
    Unary.of_le (Unary.of_length hl) (by fun_prop) (fun x => chunk_count_le _ _)
  exact PolyT.map (f := fun x i => ((l x).drop (i * m x)).take (m x)) (by fun_prop) (PolyT.range hk)

@[fun_prop] theorem polyT_bitsToNat' {α : Type} [Enc α] {f : α → List Bool} (hf : PolyT f) :
    PolyT (fun x => bitsToNat (f x)) := PolyT.comp polyT_bitsToNat hf

@[fun_prop] theorem polyT_readUnary' {α : Type} [Enc α] {f : α → List Bool} (hf : PolyT f) :
    PolyT (fun x => readUnary (f x)) := PolyT.comp polyT_readUnary hf

/-- The decoder's body after the header. -/
def decBody (p : ℕ × List Bool) : Option (List (List Lit)) :=
  if p.2 ≠ [] ∧ ((chunkL (p.1 + 1) p.2).all fun c => c.length == p.1 + 1) = true ∧
      (chunkL (p.1 + 1) p.2).length % 3 = 0 then
    some (chunkL 3 ((chunkL (p.1 + 1) p.2).map fun c => (c.headD false, bitsToNat c.tail)))
  else if p.2 = [] then some [] else none

theorem decode_eq (x : List Bool) : decode3CNF x = (readUnary x).bind decBody := by
  unfold decode3CNF
  rcases readUnary x with _ | ⟨w, rest⟩
  · rfl
  · dsimp only [bind, Option.bind]
    simp only [decBody, toChunks_eq _ (Nat.succ_pos w), toChunks_eq 3 (by norm_num : 0 < 3)]

theorem polyT_decBody : PolyT decBody := by
  unfold decBody
  fun_prop

theorem polyT_decode : PolyT decode3CNF := by
  refine PolyT.congr (f := fun x => (readUnary x).bind decBody) ?_ (fun x => (decode_eq x).symm)
  exact PolyT.optionBind (f := fun _ p => decBody p) (PolyT.comp polyT_decBody PolyT.id'.snd) (by fun_prop)

/-! ## Lexicographic comparison of number lists -/

/-- `a < b` lexicographically: compare at the first position where they differ, else by length. -/
def lexLt (a b : List ℕ) : Bool :=
  match (a.zip b).find? (fun p => p.1 != p.2) with
  | some p => decide (p.1 < p.2)
  | none => decide (a.length < b.length)

theorem lexLt_eq : ∀ a b : List ℕ, lexLt a b = decide (a < b)
  | [], [] => by simp [lexLt]
  | [], _ :: _ => by simp [lexLt]
  | _ :: _, [] => by simp [lexLt]
  | x :: a, y :: b => by
    have ih := lexLt_eq a b
    by_cases h : x = y
    · subst h
      have e : decide (x :: a < x :: b) = decide (a < b) := by simp [List.cons_lt_cons_iff]
      rw [e, ← ih]
      unfold lexLt
      simp only [List.zip_cons_cons, List.find?_cons, bne_self_eq_false, List.length_cons]
      generalize (a.zip b).find? (fun p => p.1 != p.2) = o
      cases o <;> simp
    · unfold lexLt
      simp [h, List.cons_lt_cons_iff]

@[fun_prop] theorem polyT_lexLt {α : Type} [Enc α] {a b : α → List ℕ} (ha : PolyT a) (hb : PolyT b) :
    PolyT (fun x => lexLt (a x) (b x)) := by
  have e : ∀ x, ((((a x).zip (b x)).find? (fun p => p.1 != p.2)).elim (decide ((a x).length < (b x).length))
      (fun p => decide (p.1 < p.2))) = lexLt (a x) (b x) := by
    intro x; unfold lexLt; cases ((a x).zip (b x)).find? (fun p => p.1 != p.2) <;> rfl
  refine PolyT.congr ?_ e
  fun_prop

/-! ## Sorting without duplicates, by rank -/

/-- The `k`-th element is the one with exactly `k` smaller distinct elements. -/
def rankSort {β : Type} [DecidableEq β] (lt : β → β → Bool) (d : β) (l : List β) : List β :=
  (List.range l.dedup.length).map fun k =>
    (l.dedup.find? fun e => l.dedup.countP (fun y => lt y e) == k).getD d

theorem countP_lt_sorted {β : Type} [LinearOrder β] : ∀ (S : List β), S.Pairwise (· < ·) →
    ∀ (j : ℕ) (hj : j < S.length), S.countP (fun y => decide (y < S[j])) = j
  | [], _, j, hj => by simp at hj
  | a :: S, hS, 0, _ => by
    rw [List.pairwise_cons] at hS
    simp only [List.getElem_cons_zero, List.countP_cons, lt_self_iff_false, decide_false]
    rw [List.countP_eq_zero.2]
    · rfl
    · intro y hy; simp [le_of_lt (hS.1 y hy)]
  | a :: S, hS, j + 1, hj => by
    rw [List.pairwise_cons] at hS
    simp only [List.getElem_cons_succ, List.countP_cons]
    have hj' : j < S.length := by simpa using hj
    rw [countP_lt_sorted S hS.2 j hj']
    simp [hS.1 _ (List.getElem_mem hj')]

theorem rankSort_eq {β : Type} [LinearOrder β] (lt : β → β → Bool) (hlt : ∀ y e, lt y e = decide (y < e))
    (d : β) (l : List β) : rankSort lt d l = (l.toFinset).sort (· ≤ ·) := by
  set S := (l.toFinset).sort (· ≤ ·) with hSdef
  have hS : S.Pairwise (· < ·) :=
    (List.Pairwise.and (Finset.pairwise_sort (l.toFinset) (· ≤ ·)) (Finset.sort_nodup _ _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have hmem : ∀ x, x ∈ l.dedup ↔ x ∈ S := by intro x; simp [S]
  have hperm : l.dedup.Perm S := (List.perm_ext_iff_of_nodup (List.nodup_dedup l) (Finset.sort_nodup _ _)).2 hmem
  have hlen : l.dedup.length = S.length := hperm.length_eq
  have hcount : ∀ e, l.dedup.countP (fun y => lt y e) = S.countP (fun y => decide (y < e)) := by
    intro e; simp only [hlt]; exact hperm.countP_eq _
  unfold rankSort
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hk : k < S.length := by simpa using h2
    have key : (l.dedup.find? fun e => l.dedup.countP (fun y => lt y e) == k) = some S[k] := by
      have hp : ∀ e ∈ l.dedup, (l.dedup.countP (fun y => lt y e) == k) = true ↔ e = S[k] := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem e).1 he)
        rw [hcount, countP_lt_sorted S hS j hj, beq_iff_eq]
        constructor
        · rintro rfl; rfl
        · intro h; exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).1 h
      rcases h : l.dedup.find? (fun e => l.dedup.countP (fun y => lt y e) == k) with _ | e
      · exfalso
        rw [List.find?_eq_none] at h
        have hm : S[k] ∈ l.dedup := (hmem _).2 (List.getElem_mem hk)
        exact h _ hm ((hp _ hm).2 rfl)
      · have he := List.mem_of_find?_eq_some h
        have hpe := List.find?_some h
        rw [(hp e he).1 hpe]
    rw [key]; rfl

theorem polyT_rankSort {α β : Type} [Enc α] [Enc β] [DecidableEq β] [EqT β] {lt : β → β → Bool}
    (hlt : PolyT fun p : β × β => lt p.1 p.2) (d : β) {l : α → List β} (hl : PolyT l) :
    PolyT (fun x => rankSort lt d (l x)) := by
  unfold rankSort
  have hlt' : ∀ {γ : Type} [Enc γ] {a b : γ → β}, PolyT a → PolyT b → PolyT (fun z => lt (a z) (b z)) :=
    fun ha hb => PolyT.comp hlt (PolyT.prodMk ha hb)
  have hD : PolyT fun x => (l x).dedup := by fun_prop
  have hk : Unary fun x => (l x).dedup.length := Unary.of_length hD
  refine PolyT.map (f := fun x k => ((l x).dedup.find? fun e => (l x).dedup.countP (fun y => lt y e) == k).getD d)
    ?_ (PolyT.range hk)
  refine PolyT.optionGetD ?_ (PolyT.const d)
  refine PolyT.find? (f := fun (p : α × ℕ) (e : β) => (l p.1).dedup.countP (fun y => lt y e) == p.2)
    ?_ (by fun_prop)
  refine PolyT.beq' ?_ (by fun_prop)
  exact PolyT.countP (f := fun (q : (α × ℕ) × β) (y : β) => lt y q.2) (hlt' (by fun_prop) (by fun_prop))
    (by fun_prop)

/-! ## OpenAI's output format as list operations -/

open OAI.Algorithms.SubexponentialSAT.Encoding

theorem frame_eq (bs : List Bool) : frame bs = bs.flatMap (fun b => [true, b]) ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [frame, List.foldr_cons] at ih ⊢; rw [ih]; simp

theorem encodeList_eq {γ : Type} (enc : γ → List Bool) (xs : List γ) :
    encodeList enc xs = xs.flatMap (fun a => true :: frame (enc a)) ++ [false] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [encodeList, ih, List.flatMap_cons, List.cons_append, List.append_assoc]

/-- A unary number capped by a unary bound (the cap never bites on valid codes). -/
def capNat (n : ℕ) (q : ℕ) : List Bool := (List.replicate (min q n) ()).map (fun _ => true) ++ [false]

theorem capNat_eq (n q : ℕ) (h : q ≤ n) : capNat n q = encodeNat q := by
  simp [capNat, encodeNat, Nat.min_eq_left h, List.map_replicate]

@[fun_prop] theorem polyT_capNat {α : Type} [Enc α] {L : α → List Bool} {q : α → ℕ} (hL : PolyT L) (hq : PolyT q) :
    PolyT (fun x => capNat (3 * (L x).length + 1) (q x)) := by
  unfold capNat
  have hU : Unary fun x => min (q x) (3 * (L x).length + 1) :=
    Unary.of_le ((Unary.const 3).mul (Unary.of_length hL) |>.add (Unary.const 1)) (by fun_prop)
      (fun x => Nat.min_le_right _ _)
  have hR : PolyT fun x => List.replicate (min (q x) (3 * (L x).length + 1)) () := hU
  exact PolyT.append (PolyT.map (f := fun _ _ => true) (PolyT.const true) hR) (PolyT.const _)

/-! ## The re-encoder as list operations -/

def ltN (a b : ℕ) : Bool := decide (a < b)

def fr (bs : List Bool) : List Bool := bs.flatMap (fun b => [true, b]) ++ [false]

/-- Occurring variables, sorted. -/
def vsOf (F : List (List Lit)) : List ℕ := rankSort ltN 0 (F.flatten.map Prod.snd)

/-- Sorted literal codes of one clause. -/
def codesOf (vs : List ℕ) (C : List Lit) : List ℕ :=
  rankSort ltN 0 (C.map fun l => 2 * vs.idxOf l.2 + if l.1 then 1 else 0)

/-- The body for a decoded formula; `x` only supplies the unary cap. -/
def body (x : List Bool) (F : List (List Lit)) : List Bool :=
  capNat (3 * x.length + 1) (vsOf F).length ++
    ((rankSort lexLt [] (F.map (codesOf (vsOf F)))).flatMap (fun a =>
      true :: fr ((a.flatMap fun q => true :: fr (capNat (3 * x.length + 1) q)) ++ [false]))) ++ [false]

/-- The re-encoder, list version. `badEnc` is the encoding of the fixed unsatisfiable formula. -/
def renc (badEnc : List Bool) (x : List Bool) : List Bool := (decode3CNF x).elim badEnc (body x)

@[fun_prop] theorem polyT_ltN {α : Type} [Enc α] {a b : α → ℕ} (ha : PolyT a) (hb : PolyT b) :
    PolyT (fun x => ltN (a x) (b x)) := by unfold ltN; fun_prop

@[fun_prop] theorem polyT_fr {α : Type} [Enc α] {a : α → List Bool} (ha : PolyT a) :
    PolyT (fun x => fr (a x)) := by unfold fr; fun_prop

@[fun_prop] theorem polyT_vsOf {α : Type} [Enc α] {F : α → List (List Lit)} (hF : PolyT F) :
    PolyT (fun x => vsOf (F x)) := by
  unfold vsOf
  exact polyT_rankSort (by fun_prop) 0 (by fun_prop)

@[fun_prop] theorem polyT_codesOf {α : Type} [Enc α] {vs : α → List ℕ} {C : α → List Lit} (hv : PolyT vs)
    (hC : PolyT C) : PolyT (fun x => codesOf (vs x) (C x)) := by
  unfold codesOf
  exact polyT_rankSort (by fun_prop) 0 (by fun_prop)

theorem polyT_body : PolyT (fun p : List Bool × List (List Lit) => body p.1 p.2) := by
  unfold body
  have hS : PolyT fun p : List Bool × List (List Lit) => rankSort lexLt [] (p.2.map (codesOf (vsOf p.2))) :=
    polyT_rankSort (by fun_prop) [] (by fun_prop)
  fun_prop

theorem polyT_renc (badEnc : List Bool) : PolyT (renc badEnc) := by
  unfold renc
  exact PolyT.optionElim polyT_decode (PolyT.const badEnc) polyT_body

end WeakETHBridge.Poly

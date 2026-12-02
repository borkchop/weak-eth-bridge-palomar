/-
Copyright 2026 Daniel Borkhus. Licensed under the Apache License, Version 2.0 (see LICENSE).

Ported from borkchop/weak-eth-bridge@676307b, WeakETHBridge.lean. It uses the polynomial-time
toolkit `Groundwork` and the theorem `CountKSat.exists_tmW` from anthropics/formal-math
(commit 487d55985d80f85f6b749248c513ec43eae38336, directory eth/), Copyright Anthropic, PBC,
licensed under the Apache License, Version 2.0, vendored under vendor/.
-/
module

public import WeakETHBridge.Poly

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Stage C2c: the re-encoder in polynomial time (via Anthropic's `Groundwork` toolkit) -/

namespace WeakETHBridge.C2c

open Groundwork OMA.S_weak_exponential_time_hypothesis

/-- The re-encoding as a stepped computation: all the work in `init`, no steps. -/
def M (hp : PolyT ReEnc.reenc) : Stepped (List Bool) (List Bool) where
  σ := List Bool
  init := ReEnc.reenc
  step := id
  out := some

instance (hp : PolyT ReEnc.reenc) : IsPolyT (M hp) where
  enc := inferInstanceAs (Enc (List Bool))
  carried := inferInstanceAs (Carried (List Bool))
  init := hp
  step := by show PolyT (fun x : List Bool => x); fun_prop
  out := by show PolyT (fun x : List Bool => some x); fun_prop

theorem size_list_bool (l : List Bool) : HasSize.size l = 2 * l.length + 1 := by
  show (l.map fun x => HasSize.size x + 1).sum + 1 = _
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have : HasSize.size b = 1 := rfl
    omega

theorem reenc_len_le (x : List Bool) : (ReEnc.reenc x).length ≤ (x.length + 1) ^ 3 + 6 := by
  by_cases hx : x = []
  · subst hx; rw [ReEnc.reenc_nil, ReEnc.bad_length]; omega
  · have := ReEnc.reenc_length x hx; omega

/-- If `reenc` is `PolyT`, the re-encoder hypothesis holds. -/
theorem reencoder_of_polyT (hp : PolyT ReEnc.reenc) : ReencoderHypothesis := by
  obtain ⟨N, q, -, hN⟩ := CountKSat.exists_tmW (M hp)
  let B : ℕ → ℕ := fun n => q * (n + (2 * ((n + 1) ^ 3 + 6) + 1) + 1) ^ q
  have run : ∀ x : List Bool, Nonempty (Turing.TM2OutputsInTime N.tm (List.map N.inputAlphabet.invFun x)
      (some (List.map N.outputAlphabet.invFun (ReEnc.reenc x))) (B x.length)) := by
    intro x
    have hr : (M hp).Runs x 0 (HasSize.size (ReEnc.reenc x)) (ReEnc.reenc x) :=
      Stepped.Reaches.halt rfl le_rfl
    obtain ⟨o⟩ := hN x 0 _ _ hr
    refine Compose.outputsInTime_mono o ?_
    have hs : HasSize.size (ReEnc.reenc x) ≤ 2 * ((x.length + 1) ^ 3 + 6) + 1 := by
      rw [size_list_bool]; have := reenc_len_le x; omega
    simp only [B, zero_add, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨⟨⟨N.tm, N.inputAlphabet, N.outputAlphabet⟩, B, fun x => Classical.choice (run x)⟩,
    q * 16 ^ q, 3 * q, fun n => ?_⟩
  show q * (n + (2 * ((n + 1) ^ 3 + 6) + 1) + 1) ^ q ≤ q * 16 ^ q * (n + 1) ^ (3 * q)
  have h1 : n + (2 * ((n + 1) ^ 3 + 6) + 1) + 1 ≤ 16 * (n + 1) ^ 3 := by
    have : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  calc q * (n + (2 * ((n + 1) ^ 3 + 6) + 1) + 1) ^ q ≤ q * (16 * (n + 1) ^ 3) ^ q :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = q * 16 ^ q * (n + 1) ^ (3 * q) := by rw [mul_pow, ← pow_mul]; ring

end WeakETHBridge.C2c


/-! ## The list re-encoder equals `reenc` -/

namespace WeakETHBridge.C2c

open OMA.S_weak_exponential_time_hypothesis OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Encoding WeakETHBridge.Poly Groundwork

theorem vsOf_eq (F : List (List Lit)) : vsOf F = ReEnc.vars F :=
  rankSort_eq ltN (fun _ _ => rfl) 0 _

theorem codesOf_eq (F : List (List Lit)) (C : List Lit) (hC : C ∈ F) :
    codesOf (ReEnc.vars F) C = clauseNumbers (ReEnc.clause F C hC) := by
  unfold codesOf clauseNumbers ReEnc.clause
  rw [rankSort_eq ltN (fun _ _ => rfl) 0]
  congr 1
  ext q
  simp [literalCode, ReEnc.ren]
  constructor
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨_, Or.inl ⟨b, hb, rfl⟩, by simp⟩
    · exact ⟨_, Or.inr ⟨b, hb, rfl⟩, by simp⟩
  · rintro ⟨a, (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩), rfl⟩
    · left; exact ⟨b, hb, by simp⟩
    · right; exact ⟨b, hb, by simp⟩

theorem cs_eq (F : List (List Lit)) :
    rankSort lexLt [] (F.map (codesOf (vsOf F))) = cnfNumbers (ReEnc.cnf F) := by
  have h1 : rankSort lexLt [] (F.map (codesOf (vsOf F))) =
      ((F.map (codesOf (vsOf F))).toFinset).sort (· ≤ ·) := by
    convert rankSort_eq lexLt (fun a b => (lexLt_eq a b).trans (decide_eq_decide.mpr Iff.rfl)) []
      (F.map (codesOf (vsOf F)))
  rw [h1, vsOf_eq]
  unfold cnfNumbers ReEnc.cnf
  congr 1
  ext D
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨_, ⟨C, hC, rfl⟩, (codesOf_eq F C hC).symm⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C, hC, codesOf_eq F C hC⟩


theorem code_lt {v : ℕ} (G : SAT.CNF (Fin v)) (a : List ℕ) (ha : a ∈ cnfNumbers G) (q : ℕ) (hq : q ∈ a) :
    q < 2 * v := by
  unfold cnfNumbers at ha
  rw [Finset.mem_sort, Finset.mem_image] at ha
  obtain ⟨D, -, rfl⟩ := ha
  unfold clauseNumbers at hq
  rw [Finset.mem_sort, Finset.mem_image] at hq
  obtain ⟨l, -, rfl⟩ := hq
  have := l.variable.isLt
  unfold literalCode; split <;> omega

theorem renc_eq (x : List Bool) : renc (encodeCNF ReEnc.bad) x = ReEnc.reenc x := by
  unfold renc ReEnc.reenc ReEnc.out
  rcases h : decode3CNF x with _ | F
  · rfl
  · simp only [Option.elim]
    unfold body
    have hv : (ReEnc.vars F).length ≤ x.length := by
      have := (ReEnc.decode_facts h).2; have := ReEnc.vars_length_le F; omega
    rw [cs_eq, vsOf_eq, capNat_eq _ _ (by omega), encodeCNF, encodeCNFBody, encodeList_eq,
      List.append_assoc]
    congr 2
    apply List.flatMap_congr
    intro a ha
    rw [fr, frame_eq, encodeList_eq]
    congr 3
    apply congrArg (· ++ [false])
    apply List.flatMap_congr
    intro q hq
    rw [fr, frame_eq, capNat_eq _ _ (by have := code_lt _ a ha q hq; omega)]

/-- **Stage C2c.** The re-encoder runs in polynomial time on Mathlib's `TM2`. -/
theorem polyT_reenc : PolyT ReEnc.reenc :=
  (polyT_renc (encodeCNF ReEnc.bad)).congr renc_eq

theorem reencoderHypothesis : ReencoderHypothesis := reencoder_of_polyT polyT_reenc

/-- **The bridge, unconditional**: the site's Weak ETH implies OpenAI's `WeakETH`. -/
theorem siteWeakETH_implies_openAI_WeakETH_unconditional :
    OMA.S_weak_exponential_time_hypothesis.SiteWeakETH → OAI.Computability.MultitapeWeakETH.WeakETH :=
  siteWeakETH_implies_openAI_WeakETH'' reencoderHypothesis


end WeakETHBridge.C2c

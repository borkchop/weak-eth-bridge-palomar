/-
Copyright 2026 Daniel Borkhus. Licensed under the Apache License, Version 2.0 (see LICENSE).

Ported from borkchop/weak-eth-bridge@676307b, WeakETHBridge.lean. It uses the polynomial-time
toolkit `Groundwork` and the theorem `CountKSat.exists_tmW` from anthropics/formal-math
(commit 487d55985d80f85f6b749248c513ec43eae38336, directory eth/), Copyright Anthropic, PBC,
licensed under the Apache License, Version 2.0, vendored under vendor/.
-/
module

public import WeakETHBridge.Defs
public import CountKSat.Host
public import ToTuring.Lib.Bool
public import ToTuring.Lib.Int
public import ToTuring.Lib.List1
public import ToTuring.Lib.List1b
public import ToTuring.Lib.List2
public import ToTuring.Lib.List3
public import ToTuring.Lib.Nat1
public import ToTuring.Lib.Nat1b
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary
public import ToTuring.Closure.Basic
public import ToTuring.Closure.Cases
public import ToTuring.Closure.Fold
public import Mathlib

@[expose] public section

/-! # Stage A: the site's Weak ETH implies OpenAI's `WeakETH`, modulo one simulation hypothesis. -/

namespace WeakETHBridge

open OMA.S_weak_exponential_time_hypothesis OAI.DepthThreeLowerBound
open OAI.Algorithms.SubexponentialSAT OAI.Computability.MultitapeWeakETH
open Computability Turing Filter

/-- **Simulation hypothesis.** A deterministic multitape decider for OpenAI-encoded 3-SAT gives a
Mathlib `TM2` decider for the site's encoding with polynomial overhead: if `M` decides every
width-≤3 CNF on `v` variables within `T v ℓ` steps (`ℓ` = length of its OpenAI encoding, `T`
monotone), then some `TM2` machine decides the site's 3-SAT language within
`a · (T L (L+1)^3 + L + 1)^e` steps on inputs of length `L`. Behind this: renaming a site
formula to its occurring variables gives `v ≤ L` and OpenAI encoding length `≤ (L+1)^3`; the
re-encoding is polynomial time; and multitape machines are simulated on stacks with constant
overhead per step. -/
def SimulationHypothesis : Prop :=
  ∀ M : FiniteMultiTapeMachine, ∃ a e : ℕ, ∀ T : ℕ → ℕ → ℕ,
    (∀ v v' ℓ ℓ', v ≤ v' → ℓ ≤ ℓ' → T v ℓ ≤ T v' ℓ') →
    (∀ v (F : SAT.CNF (Fin v)), SAT.WidthAtMost 3 F →
      ∃ t ≤ T v (Encoding.encodeCNF F).length,
        MultiTapeHaltsIn M (Encoding.encodeCNF F) (satAnswer v F) t) →
    ∃ h : TM2ComputableInTime id encodeBool threeSATDec,
      ∀ L, h.time L ≤ a * (T L ((L + 1) ^ 3) + L + 1) ^ e

/-- Exponent growth: `A x^p + k log₂(x+2) ≤ x^q` eventually, for `0 < p < q`. -/
lemma eventually_exponent_le (A : ℝ) (hA : 0 ≤ A) (k : ℕ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ∀ᶠ x : ℝ in atTop, A * x ^ p + k * Real.logb 2 (x + 2) ≤ x ^ q := by
  have hq : 0 < q := hp.trans hpq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- (1) A x^p ≤ x^q / 3
  have h1 : ∀ᶠ x : ℝ in atTop, A * x ^ p ≤ x ^ q / 3 := by
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually_ge_atTop (3 * (A + 1))
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx0.le _
    have : x ^ q = x ^ p * x ^ (q - p) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rw [this]; nlinarith
  -- (2) k log₂ x ≤ x^q / 3
  have h2 : ∀ᶠ x : ℝ in atTop, (k : ℝ) * (Real.log x / Real.log 2) ≤ x ^ q / 3 := by
    have hc : 0 < Real.log 2 / (3 * ((k : ℝ) + 1)) := by positivity
    have hlo := (isLittleO_log_rpow_atTop hq).def hc
    filter_upwards [hlo, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hxq : 0 ≤ x ^ q := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlogx, Real.norm_of_nonneg hxq] at hx
    have hk : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hlog2]
    calc (k : ℝ) * Real.log x ≤ ((k : ℝ) + 1) * (Real.log 2 / (3 * ((k : ℝ) + 1)) * x ^ q) :=
          mul_le_mul hk hx hlogx (by positivity)
      _ = x ^ q / 3 * Real.log 2 := by field_simp
  -- (3) k log₂ 3 ≤ x^q / 3
  have h3 : ∀ᶠ x : ℝ in atTop, (k : ℝ) * (Real.log 3 / Real.log 2) ≤ x ^ q / 3 := by
    have ht := (tendsto_rpow_atTop hq).eventually_ge_atTop (3 * ((k : ℝ) * (Real.log 3 / Real.log 2)))
    filter_upwards [ht] with x hx; linarith
  filter_upwards [h1, h2, h3, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx3 hx
  have hlog : Real.logb 2 (x + 2) ≤ Real.log 3 / Real.log 2 + Real.log x / Real.log 2 := by
    rw [Real.logb, ← add_div]
    apply div_le_div_of_nonneg_right _ hlog2.le
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left hlog hk0]

/-- The running-time function obtained from a power-saving multitape decider. -/
noncomputable def timeFn (η : ℝ) (C d : ℕ) (v ℓ : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((C : ℝ) * (v : ℝ) ^ (1 - η)) * (((1 + v + ℓ : ℕ) : ℝ)) ^ d⌉₊

lemma timeFn_mono (η : ℝ) (hη1 : η < 1) (C d : ℕ) :
    ∀ v v' ℓ ℓ', v ≤ v' → ℓ ≤ ℓ' → timeFn η C d v ℓ ≤ timeFn η C d v' ℓ' := by
  intro v v' ℓ ℓ' hv hℓ
  unfold timeFn
  apply Nat.ceil_mono
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg C)
    exact Real.rpow_le_rpow (Nat.cast_nonneg v) (by exact_mod_cast hv) (by linarith)
  · apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (by omega : 1 + v + ℓ ≤ 1 + v' + ℓ')

/-- Pointwise bound on the simulated running time. -/
lemma pointwise (η : ℝ) (hη1 : η < 1) (C d a e L : ℕ) :
    ((a * (timeFn η C d L ((L + 1) ^ 3) + L + 1) ^ e : ℕ) : ℝ) ≤
      a * 2 ^ e * (2 : ℝ) ^ ((e * C : ℕ) * (L : ℝ) ^ (1 - η)
        + (e * (3 * d + 1) : ℕ) * Real.logb 2 ((L : ℝ) + 2)) := by
  set X : ℝ := (2 : ℝ) ^ ((C : ℝ) * (L : ℝ) ^ (1 - η)) with hX
  set P : ℝ := (((1 + L + (L + 1) ^ 3 : ℕ) : ℝ)) ^ d with hP
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hL2 : (1 : ℝ) ≤ (L : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) L; linarith
  have hP1 : P ≤ ((L : ℝ) + 2) ^ (3 * d) := by
    rw [hP, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    have := Nat.cast_nonneg (α := ℝ) L
    nlinarith [sq_nonneg (L : ℝ)]
  have hP0 : 0 ≤ P := by positivity
  have hceil : (timeFn η C d L ((L + 1) ^ 3) : ℝ) ≤ X * P + 1 := by
    unfold timeFn
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hpow1 : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ (3 * d) := one_le_pow₀ hL2
  have hbase : (timeFn η C d L ((L + 1) ^ 3) : ℝ) + L + 1 ≤ 2 * X * ((L : ℝ) + 2) ^ (3 * d + 1) := by
    have h1 : X * P ≤ X * ((L : ℝ) + 2) ^ (3 * d + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      calc P ≤ ((L : ℝ) + 2) ^ (3 * d) := hP1
        _ ≤ ((L : ℝ) + 2) ^ (3 * d + 1) := pow_le_pow_right₀ hL2 (by omega)
    have h2 : (L : ℝ) + 2 ≤ X * ((L : ℝ) + 2) ^ (3 * d + 1) := by
      rw [pow_succ]
      nlinarith [mul_le_mul hX1 hpow1 zero_le_one (by linarith)]
    linarith
  have hXe : X ^ e = (2 : ℝ) ^ ((e * C : ℕ) * (L : ℝ) ^ (1 - η)) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
  have hYe : (((L : ℝ) + 2) ^ (3 * d + 1)) ^ e =
      (2 : ℝ) ^ ((e * (3 * d + 1) : ℕ) * Real.logb 2 ((L : ℝ) + 2)) := by
    have hY : ((L : ℝ) + 2) = (2 : ℝ) ^ (Real.logb 2 ((L : ℝ) + 2)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    calc (((L : ℝ) + 2) ^ (3 * d + 1)) ^ e = ((L : ℝ) + 2) ^ (e * (3 * d + 1)) := by
          rw [← pow_mul, mul_comm]
      _ = ((2 : ℝ) ^ (Real.logb 2 ((L : ℝ) + 2))) ^ (e * (3 * d + 1)) := by
          nth_rewrite 1 [hY]; rfl
      _ = (2 : ℝ) ^ (Real.logb 2 ((L : ℝ) + 2) * ((e * (3 * d + 1) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = _ := by ring_nf
  have hexp : (2 * X * ((L : ℝ) + 2) ^ (3 * d + 1)) ^ e =
      2 ^ e * (2 : ℝ) ^ ((e * C : ℕ) * (L : ℝ) ^ (1 - η)
        + (e * (3 * d + 1) : ℕ) * Real.logb 2 ((L : ℝ) + 2)) := by
    rw [Real.rpow_add (by norm_num), mul_pow, mul_pow, hXe, hYe]; ring
  push_cast
  calc (a : ℝ) * ((timeFn η C d L ((L + 1) ^ 3) : ℝ) + L + 1) ^ e
      ≤ a * (2 * X * ((L : ℝ) + 2) ^ (3 * d + 1)) ^ e := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg a)
        exact pow_le_pow_left₀ (by positivity) hbase e
    _ = _ := by rw [hexp]; push_cast; ring

/-- For every `L`, the simulated running time is at most `K · 2^(L^(1-η/2))`. -/
lemma global_bound (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (C d a e : ℕ) :
    ∃ K : ℝ, ∀ L : ℕ, ((a * (timeFn η C d L ((L + 1) ^ 3) + L + 1) ^ e : ℕ) : ℝ) ≤
      K * 2 ^ ((L : ℝ) ^ (1 - η / 2)) := by
  have hev := eventually_exponent_le ((e * C : ℕ) : ℝ) (Nat.cast_nonneg _) (e * (3 * d + 1))
    (p := 1 - η) (q := 1 - η / 2) (by linarith) (by linarith)
  have hevN := tendsto_natCast_atTop_atTop.eventually hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevN
  set f : ℕ → ℝ := fun L => ((a * (timeFn η C d L ((L + 1) ^ 3) + L + 1) ^ e : ℕ) : ℝ) with hf
  refine ⟨(a : ℝ) * 2 ^ e + ∑ i ∈ Finset.range N, f i, fun L => ?_⟩
  have hg1 : (1 : ℝ) ≤ 2 ^ ((L : ℝ) ^ (1 - η / 2)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hS0 : 0 ≤ ∑ i ∈ Finset.range N, f i := Finset.sum_nonneg (fun i _ => by simp only [hf]; positivity)
  have ha0 : (0 : ℝ) ≤ a * 2 ^ e := by positivity
  rcases lt_or_ge L N with hL | hL
  · have : f L ≤ ∑ i ∈ Finset.range N, f i :=
      Finset.single_le_sum (fun i _ => by simp only [hf]; positivity) (Finset.mem_range.mpr hL)
    calc f L ≤ ∑ i ∈ Finset.range N, f i := this
      _ ≤ (∑ i ∈ Finset.range N, f i) * 2 ^ ((L : ℝ) ^ (1 - η / 2)) := le_mul_of_one_le_right hS0 hg1
      _ ≤ _ := by nlinarith
  · have hp := pointwise η hη1 C d a e L
    have hexpo := hN L hL
    have h2 : (2 : ℝ) ^ ((e * C : ℕ) * (L : ℝ) ^ (1 - η)
        + (e * (3 * d + 1) : ℕ) * Real.logb 2 ((L : ℝ) + 2)) ≤ 2 ^ ((L : ℝ) ^ (1 - η / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hexpo)
    calc f L ≤ _ := hp
      _ ≤ (a : ℝ) * 2 ^ e * 2 ^ ((L : ℝ) ^ (1 - η / 2)) := mul_le_mul_of_nonneg_left h2 ha0
      _ ≤ _ := by nlinarith

/-- **Stage A bridge.** Under the simulation hypothesis, the site's Weak ETH implies OpenAI's
`WeakETH` (openai/math family 379, `OAI.Computability.MultitapeWeakETH.WeakETH`). -/
theorem siteWeakETH_implies_openAI_WeakETH_of_sim (hsim : SimulationHypothesis) :
    SiteWeakETH → WeakETH := by
  intro hsite hpsd
  obtain ⟨η, C, d, M, hη0, hη1, hM⟩ := hpsd
  obtain ⟨a, e, hae⟩ := hsim M
  obtain ⟨h, hh⟩ := hae (timeFn η C d) (timeFn_mono η hη1 C d) (by
    intro v F hF
    obtain ⟨t, ht, htb⟩ := hM v F hF
    refine ⟨t, ?_, ht⟩
    unfold timeFn
    exact_mod_cast htb.trans (Nat.le_ceil _))
  obtain ⟨K, hK⟩ := global_bound η hη0 hη1 C d a e
  exact hsite (η / 2) (by linarith) (by linarith) K ⟨h, fun L => (by exact_mod_cast hh L : (h.time L : ℝ) ≤ _).trans (hK L)⟩

end WeakETHBridge

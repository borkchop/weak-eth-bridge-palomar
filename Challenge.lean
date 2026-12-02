/-
Copyright 2026 Daniel Borkhus. Licensed under the Apache License, Version 2.0 (see LICENSE).

This file contains, verbatim, definitions from openai/math (commit
3344da59991ed94f9ba711217b29c1d760badfa6, file lean/ComparatorChallenges/MultitapeWeakETH.lean,
lines 19-175), Copyright OpenAI, licensed under the Apache License, Version 2.0.
Modification: a closing `end OAI.Computability` was added so the excerpt is a complete namespace
block; nothing else in the excerpt was changed.

It also contains the definitions of the Lean statement drafted for the Left to Solve problem
proposal "The Weak Exponential Time Hypothesis (Satisfiability Hypothesis)"
(lefttosolve2/open-math-agents pull request 167973).
-/
module

public import Mathlib

/-!
# The textbook Weak ETH implies OpenAI's multitape `WeakETH`

* `OMA.S_weak_exponential_time_hypothesis.SiteWeakETH` is the textbook Weak Exponential Time
  Hypothesis: for no `0 < ε < 1` and no constant `C` does a Mathlib `TM2` machine decide 3-SAT
  (on a plain bitstring encoding of 3-CNFs) within `C · 2 ^ (L ^ (1 - ε))` steps on inputs of
  length `L`.
* `OAI.Computability.MultitapeWeakETH.WeakETH` is, verbatim, the hypothesis of OpenAI's
  comparator-certified multitape-multiplication lower bound `main_of_weakETH` (openai/math): no
  deterministic finite multitape machine decides CNF satisfiability with a power saving in the
  exponent, measured by variable count, allowing polynomial input overhead.

The headline theorem `WeakETHBridge.siteWeakETH_implies_openAI_WeakETH` states that the first
implies the second.
-/

@[expose] public section

/-! ## OpenAI definitions, copied verbatim from openai/math@3344da5
lean/ComparatorChallenges/MultitapeWeakETH.lean (Apache-2.0). -/

namespace OAI.DepthThreeLowerBound

universe uS uK uGamma uQ

def runSteps {S : Type uS} (step : S → Option S) (n : ℕ) (c : Option S) : Option S :=
  (fun oc => oc.bind step)^[n] c

inductive HeadMove
  | left
  | stay
  | right

def HeadMove.apply {Γ : Type uGamma} [Inhabited Γ] : HeadMove → Turing.Tape Γ → Turing.Tape Γ
  | .left, t => t.move Turing.Dir.left
  | .stay, t => t
  | .right, t => t.move Turing.Dir.right

structure MultiTapeCfg (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) [Inhabited Γ] where
  q : Q
  tapes : K → Turing.Tape Γ

abbrev MultiTapeCode (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) :=
  Q → (K → Γ) → Option (Q × (K → Γ) × (K → HeadMove))

def multiTapeUpdate {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (c : MultiTapeCfg K Γ Q) (q : Q) (writes : K → Γ) (moves : K → HeadMove) :
    MultiTapeCfg K Γ Q :=
  ⟨q, fun k => (moves k).apply ((c.tapes k).write (writes k))⟩

def multiTapeStep {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (code : MultiTapeCode K Γ Q) (c : MultiTapeCfg K Γ Q) : Option (MultiTapeCfg K Γ Q) :=
  (code c.q (fun k => (c.tapes k).head)).map fun out =>
    multiTapeUpdate c out.1 out.2.1 out.2.2

structure FiniteMultiTapeMachine where
  K : Type
  [tapeFinite : Fintype K]
  [tapeDecidableEq : DecidableEq K]
  inputTape : K
  Γ : Type
  [alphabetInhabited : Inhabited Γ]
  [alphabetFinite : Fintype Γ]
  Q : Type
  [stateFinite : Fintype Q]
  initialState : Q
  inputSymbol : Bool → Γ
  input_injective : Function.Injective inputSymbol
  input_ne_blank : ∀ b, inputSymbol b ≠ default
  code : MultiTapeCode K Γ Q
  accept : Q → Bool

attribute [instance] FiniteMultiTapeMachine.tapeFinite
  FiniteMultiTapeMachine.tapeDecidableEq FiniteMultiTapeMachine.alphabetInhabited
  FiniteMultiTapeMachine.alphabetFinite FiniteMultiTapeMachine.stateFinite

namespace FiniteMultiTapeMachine

abbrev Cfg (M : FiniteMultiTapeMachine) := MultiTapeCfg M.K M.Γ M.Q

abbrev step (M : FiniteMultiTapeMachine) : M.Cfg → Option M.Cfg :=
  multiTapeStep M.code

def init (M : FiniteMultiTapeMachine) (input : List Bool) : M.Cfg :=
  ⟨M.initialState, fun k =>
    if k = M.inputTape then Turing.Tape.mk₁ (input.map M.inputSymbol)
    else Turing.Tape.mk₁ []⟩

end FiniteMultiTapeMachine

def MultiTapeHaltsIn (M : FiniteMultiTapeMachine) (input : List Bool)
    (output : Bool) (time : ℕ) : Prop :=
  ∃ k ≤ time, ∃ c : M.Cfg,
    runSteps M.step k (some (M.init input)) = some c ∧
    M.step c = none ∧ M.accept c.q = output

end OAI.DepthThreeLowerBound

namespace OAI.Algorithms.SubexponentialSAT.SAT

universe u

abbrev Assignment (V : Type u) := V → Bool

structure Literal (V : Type u) where
  «variable» : V
  positive : Bool
  deriving DecidableEq

abbrev Clause (V : Type u) := Finset (Literal V)
abbrev CNF (V : Type u) := Finset (Clause V)

variable {V : Type u}

def Literal.eval (a : Assignment V) (l : Literal V) : Bool :=
  a l.variable == l.positive

variable [DecidableEq V]

def Clause.eval (a : Assignment V) (C : Clause V) : Bool :=
  decide (∃ l ∈ C, l.eval a = true)

def CNF.eval (a : Assignment V) (F : CNF V) : Bool :=
  decide (∀ C ∈ F, C.eval a = true)

def Satisfiable (F : CNF V) : Prop := ∃ a : Assignment V, F.eval a = true

def WidthAtMost (k : ℕ) (F : CNF V) : Prop := ∀ C ∈ F, C.card ≤ k

end OAI.Algorithms.SubexponentialSAT.SAT

namespace OAI.Algorithms.SubexponentialSAT.Encoding

def encodeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

def frame (bits : List Bool) : List Bool :=
  bits.foldr (fun b rest => true :: b :: rest) [false]

def encodeList {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (frame (enc a) ++ encodeList enc as)

def literalCode {n : ℕ} (l : SAT.Literal (Fin n)) : ℕ :=
  2 * l.variable.val + if l.positive then 1 else 0

def clauseNumbers {n : ℕ} (C : SAT.Clause (Fin n)) : List ℕ :=
  (C.image literalCode).sort (· ≤ ·)

def cnfNumbers {n : ℕ} (F : SAT.CNF (Fin n)) : List (List ℕ) :=
  (F.image clauseNumbers).sort (· ≤ ·)

def encodeCNFBody {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeList (encodeList encodeNat) (cnfNumbers F)

def encodeCNF {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeNat n ++ encodeCNFBody F

end OAI.Algorithms.SubexponentialSAT.Encoding

namespace OAI.Computability

namespace MultitapeWeakETH

open OAI.DepthThreeLowerBound OAI.Algorithms.SubexponentialSAT

def PowerSavingDecision (answer : ∀ v, SAT.CNF (Fin v) → Bool) : Prop :=
  ∃ (η : ℝ) (C d : ℕ) (M : FiniteMultiTapeMachine), 0 < η ∧ η < 1 ∧
    ∀ v (formula : SAT.CNF (Fin v)), SAT.WidthAtMost 3 formula →
      ∃ t : ℕ, MultiTapeHaltsIn M (Encoding.encodeCNF formula) (answer v formula) t ∧
        (t : ℝ) ≤ (2 : ℝ) ^ (C * (v : ℝ) ^ (1 - η)) *
          (1 + v + (Encoding.encodeCNF formula).length : ℕ) ^ d

noncomputable def satAnswer (v : ℕ) (formula : SAT.CNF (Fin v)) : Bool := by
  classical exact decide (SAT.Satisfiable formula)

def WeakETH : Prop := ¬ PowerSavingDecision satAnswer

end MultitapeWeakETH

end OAI.Computability

/-! ## The site's statement definitions (statements/weak-exponential-time-hypothesis.lean, as drafted). -/

namespace OMA.S_weak_exponential_time_hypothesis

open Computability Turing

/-- Read a unary header `true^w false`; `none` if the string ends first. -/
def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: l => some (0, l)
  | true :: l => (readUnary l).map fun p => (p.1 + 1, p.2)

/-- Big-endian bits to a natural number. -/
def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- A literal: (polarity, variable index). The literal is true under `a` when `a index = polarity`. -/
abbrev Lit := Bool × ℕ

/-- Decode `1^w 0` followed by literals of `w + 1` bits each (polarity bit, then the `w`-bit index),
grouped three per clause. Strings that are not well formed decode to `none`. -/
def decode3CNF (x : List Bool) : Option (List (List Lit)) := do
  let (w, rest) ← readUnary x
  let chunks := rest.toChunks (w + 1)
  if rest ≠ [] ∧ (chunks.all fun c => c.length == w + 1) ∧ chunks.length % 3 = 0 then
    let lits : List Lit := chunks.map fun c => (c.headD false, bitsToNat c.tail)
    some (lits.toChunks 3)
  else if rest = [] then some [] else none

/-- The 3-SAT language on bitstrings: the string encodes a 3-CNF with a satisfying assignment. -/
def ThreeSAT (x : List Bool) : Prop :=
  ∃ F, decode3CNF x = some F ∧ ∃ a : ℕ → Bool, ∀ C ∈ F, ∃ l ∈ C, a l.2 = l.1

open Classical in
/-- The Boolean decision function of 3-SAT. -/
noncomputable def threeSATDec (x : List Bool) : Bool := decide (ThreeSAT x)

open Computability Turing

/-- The site's Weak ETH (the `main` statement of the proposal's Lean file). -/
def SiteWeakETH : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C : ℝ,
    ¬ ∃ h : TM2ComputableInTime id encodeBool threeSATDec,
      ∀ L : ℕ, (h.time L : ℝ) ≤ C * 2 ^ ((L : ℝ) ^ (1 - ε))

end OMA.S_weak_exponential_time_hypothesis

/-- **The textbook Weak ETH implies OpenAI's `WeakETH`.** -/
theorem WeakETHBridge.siteWeakETH_implies_openAI_WeakETH :
    OMA.S_weak_exponential_time_hypothesis.SiteWeakETH →
      OAI.Computability.MultitapeWeakETH.WeakETH := by
  sorry

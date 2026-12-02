/-
Copyright 2026 Daniel Borkhus. Licensed under the Apache License, Version 2.0 (see LICENSE).

Ported from borkchop/weak-eth-bridge@676307b, WeakETHBridge.lean. It uses the polynomial-time
toolkit `Groundwork` and the theorem `CountKSat.exists_tmW` from anthropics/formal-math
(commit 487d55985d80f85f6b749248c513ec43eae38336, directory eth/), Copyright Anthropic, PBC,
licensed under the Apache License, Version 2.0, vendored under vendor/.
-/
module

public import WeakETHBridge.Sim

@[expose] public section

/-! # Stage C1: composing two Mathlib `FinTM2` machines (time bounds add). -/

set_option linter.unusedSectionVars false

namespace WeakETHBridge.Compose

open Turing Computability

variable (A B : FinTM2) (f : A.Γ A.k₁ → B.Γ B.k₀) [Inhabited (B.Γ B.k₀)]

/-- Stacks: `A`'s, `B`'s, and one temporary stack. -/
abbrev CK := A.K ⊕ B.K ⊕ Unit

@[reducible] def CΓ : CK A B → Type
  | .inl a => A.Γ a
  | .inr (.inl b) => B.Γ b
  | .inr (.inr _) => B.Γ B.k₀

/-- Labels: `A`'s, `B`'s, and two transfer labels. -/
abbrev CΛ := A.Λ ⊕ B.Λ ⊕ Fin 2

abbrev Cσ := A.σ × B.σ × Option (B.Γ B.k₀)

abbrev tmp : CK A B := .inr (.inr ())

abbrev CStmt := TM2.Stmt (CΓ A B) (CΛ A B) (Cσ A B)

/-- `A`'s program inside the composite; `halt` becomes a jump to the transfer. -/
def liftA : TM2.Stmt A.Γ A.Λ A.σ → CStmt A B
  | .push k g q => .push (.inl k) (fun w => g w.1) (liftA q)
  | .peek k g q => .peek (.inl k) (fun w o => (g w.1 o, w.2)) (liftA q)
  | .pop k g q => .pop (.inl k) (fun w o => (g w.1 o, w.2)) (liftA q)
  | .load g q => .load (fun w => (g w.1, w.2)) (liftA q)
  | .branch p q₁ q₂ => .branch (fun w => p w.1) (liftA q₁) (liftA q₂)
  | .goto l => .goto (fun w => .inl (l w.1))
  | .halt => .goto (fun _ => .inr (.inr 0))

/-- `B`'s program inside the composite. -/
def liftB : TM2.Stmt B.Γ B.Λ B.σ → CStmt A B
  | .push k g q => .push (.inr (.inl k)) (fun w => g w.2.1) (liftB q)
  | .peek k g q => .peek (.inr (.inl k)) (fun w o => (w.1, g w.2.1 o, w.2.2)) (liftB q)
  | .pop k g q => .pop (.inr (.inl k)) (fun w o => (w.1, g w.2.1 o, w.2.2)) (liftB q)
  | .load g q => .load (fun w => (w.1, g w.2.1, w.2.2)) (liftB q)
  | .branch p q₁ q₂ => .branch (fun w => p w.2.1) (liftB q₁) (liftB q₂)
  | .goto l => .goto (fun w => .inr (.inl (l w.2.1)))
  | .halt => .halt

/-- The transfer: label 0 moves `A`'s output (mapped by `f`) onto the temporary stack,
label 1 moves it onto `B`'s input stack, restoring the order, then `B` starts. -/
def prog : CΛ A B → CStmt A B
  | .inl l => liftA A B (A.m l)
  | .inr (.inl l) => liftB A B (B.m l)
  | .inr (.inr 0) =>
    .pop (.inl A.k₁) (fun w o => (w.1, w.2.1, o.map f)) <|
      .branch (fun w => w.2.2.isSome)
        (.push (tmp A B) (fun w => w.2.2.getD default) (.goto fun _ => .inr (.inr 0)))
        (.goto fun _ => .inr (.inr 1))
  | .inr (.inr 1) =>
    .pop (tmp A B) (fun w o => (w.1, w.2.1, o)) <|
      .branch (fun w => w.2.2.isSome)
        (.push (.inr (.inl B.k₀)) (fun w => w.2.2.getD default) (.goto fun _ => .inr (.inr 1)))
        (.goto fun _ => .inr (.inl B.main))

/-- The composite machine. -/
def tm : FinTM2 :=
  haveI := A.kFin; haveI := B.kFin; haveI := A.ΛFin; haveI := B.ΛFin; haveI := A.σFin; haveI := B.σFin; haveI := B.Γk₀Fin
  { K := CK A B
    k₀ := .inl A.k₀
    k₁ := .inr (.inl B.k₁)
    Γ := CΓ A B
    Λ := CΛ A B
    main := .inl A.main
    σ := Cσ A B
    initialState := (A.initialState, B.initialState, none)
    Γk₀Fin := A.Γk₀Fin
    m := prog A B f }

/-! ## Lifting `A` -/

abbrev CStk := ∀ k : CK A B, List (CΓ A B k)
abbrev CCfg := TM2.Cfg (CΓ A B) (CΛ A B) (Cσ A B)

variable {A B}

/-- `A`'s stacks inside the composite. -/
def rA (S : CStk A B) : ∀ a : A.K, List (A.Γ a) := fun a => S (.inl a)

/-- Replace `A`'s stacks. -/
def mA (S : CStk A B) (SA : ∀ a : A.K, List (A.Γ a)) : CStk A B
  | .inl a => SA a
  | .inr x => S (.inr x)

def lA : Option A.Λ → Option (CΛ A B)
  | none => some (.inr (.inr 0))
  | some l => some (.inl l)

theorem rA_update (S : CStk A B) (k : A.K) (x : List (A.Γ k)) :
    rA (Function.update S (.inl k) x) = Function.update (rA S) k x := by
  funext a
  by_cases h : a = k
  · subst h; simp [rA]
  · simp [rA, Function.update, h]

theorem mA_update (S : CStk A B) (k : A.K) (x : List (A.Γ k)) (SA) :
    mA (Function.update S (.inl k) x) SA = mA S SA := by
  funext c; rcases c with a | y
  · rfl
  · simp [mA, Function.update]

theorem stepAux_liftA (q : TM2.Stmt A.Γ A.Λ A.σ) (v : A.σ) (w : B.σ × Option (B.Γ B.k₀))
    (S : CStk A B) :
    TM2.stepAux (liftA A B q) (v, w) S =
      (⟨lA (TM2.stepAux q v (rA S)).l, ((TM2.stepAux q v (rA S)).var, w),
        mA S (TM2.stepAux q v (rA S)).stk⟩ : CCfg A B) := by
  induction q generalizing v S with
  | push k g q ih =>
    simp only [liftA, TM2.stepAux]; rw [ih, rA_update, mA_update]; rfl
  | peek k g q ih => simp only [liftA, TM2.stepAux]; rw [ih]; rfl
  | pop k g q ih =>
    simp only [liftA, TM2.stepAux]; rw [ih, rA_update, mA_update]; rfl
  | load g q ih => simp only [liftA, TM2.stepAux]; rw [ih]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftA, TM2.stepAux]; cases p v <;> simp [ih₁, ih₂]
  | goto l => simp only [liftA, TM2.stepAux, lA]; congr 1; funext c; rcases c <;> rfl
  | halt => simp only [liftA, TM2.stepAux, lA]; congr 1; funext c; rcases c <;> rfl

/-! ## Lifting `B` -/

def rB (S : CStk A B) : ∀ b : B.K, List (B.Γ b) := fun b => S (.inr (.inl b))

def mB (S : CStk A B) (SB : ∀ b : B.K, List (B.Γ b)) : CStk A B
  | .inl a => S (.inl a)
  | .inr (.inl b) => SB b
  | .inr (.inr u) => S (.inr (.inr u))

def lB : Option B.Λ → Option (CΛ A B)
  | none => none
  | some l => some (.inr (.inl l))

theorem rB_update (S : CStk A B) (k : B.K) (x : List (B.Γ k)) :
    rB (Function.update S (.inr (.inl k)) x) = Function.update (rB S) k x := by
  funext b
  by_cases h : b = k
  · subst h; simp [rB]
  · simp [rB, Function.update, h]

theorem mB_update (S : CStk A B) (k : B.K) (x : List (B.Γ k)) (SB) :
    mB (Function.update S (.inr (.inl k)) x) SB = mB S SB := by
  funext c; rcases c with a | b | u
  · simp [mB, Function.update]
  · rfl
  · simp [mB, Function.update]

theorem stepAux_liftB (q : TM2.Stmt B.Γ B.Λ B.σ) (a : A.σ) (v : B.σ) (o : Option (B.Γ B.k₀))
    (S : CStk A B) :
    TM2.stepAux (liftB A B q) (a, v, o) S =
      (⟨lB (TM2.stepAux q v (rB S)).l, (a, (TM2.stepAux q v (rB S)).var, o),
        mB S (TM2.stepAux q v (rB S)).stk⟩ : CCfg A B) := by
  induction q generalizing v S with
  | push k g q ih =>
    simp only [liftB, TM2.stepAux]; rw [ih, rB_update, mB_update]; rfl
  | peek k g q ih => simp only [liftB, TM2.stepAux]; rw [ih]; rfl
  | pop k g q ih =>
    simp only [liftB, TM2.stepAux]; rw [ih, rB_update, mB_update]; rfl
  | load g q ih => simp only [liftB, TM2.stepAux]; rw [ih]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftB, TM2.stepAux]; cases p v <;> simp [ih₁, ih₂]
  | goto l => simp only [liftB, TM2.stepAux, lB]; congr 1; funext c; rcases c with _ | _ | _ <;> rfl
  | halt => simp only [liftB, TM2.stepAux, lB]; congr 1; funext c; rcases c with _ | _ | _ <;> rfl

/-! ## Runs -/

/-- Lifting a run along a map that commutes with steps. -/
theorem iter_lift {α β : Type*} (f : α → Option α) (g : β → Option β) (L : α → β)
    (h : ∀ x y, f x = some y → g (L x) = some (L y)) :
    ∀ n a b, (flip bind f)^[n] (some a) = some b → (flip bind g)^[n] (some (L a)) = some (L b) := by
  intro n
  induction n with
  | zero => intro a b hab; simp only [Function.iterate_zero, id] at hab ⊢; rw [Option.some.inj hab]
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    change (flip bind f)^[n] (f a) = some b at hab
    change (flip bind g)^[n] (g (L a)) = some (L b)
    rcases hfa : f a with _ | a1
    · rw [hfa] at hab
      have : ∀ m, (flip bind f)^[m] (none : Option α) = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [this] at hab; cases hab
    · rw [hfa] at hab; rw [h a a1 hfa]; exact ih a1 b hab


/-- `A`'s configuration inside the composite (`B` idle, its stacks empty). -/
def LA (a : TM2.Cfg A.Γ A.Λ A.σ) : CCfg A B :=
  ⟨lA a.l, (a.var, B.initialState, none), mA (fun _ => []) a.stk⟩

theorem step_LA (x y : TM2.Cfg A.Γ A.Λ A.σ) (h : TM2.step A.m x = some y) :
    TM2.step (prog A B f) (LA x) = some (LA y) := by
  rcases x with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [LA, lA, TM2.step, prog]
    rw [stepAux_liftA]
    rfl

/-- `B`'s configuration inside the composite (`A` finished, its stacks empty). -/
def LB (b : TM2.Cfg B.Γ B.Λ B.σ) : CCfg A B :=
  ⟨lB b.l, (A.initialState, b.var, none), mB (fun _ => []) b.stk⟩

theorem step_LB (x y : TM2.Cfg B.Γ B.Λ B.σ) (h : TM2.step B.m x = some y) :
    TM2.step (prog A B f) (LB x) = some (LB y) := by
  rcases x with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [LB, lB, TM2.step, prog]
    rw [stepAux_liftB]
    rfl

/-! ## The transfer -/

/-- `n` steps of the composite. -/
def run (n : ℕ) (c : CCfg A B) : Option (CCfg A B) := (flip bind (TM2.step (prog A B f)))^[n] (some c)

theorem run_succ (n : ℕ) (a b : CCfg A B) (h : TM2.step (prog A B f) a = some b) :
    run f (n + 1) a = run f n b := by
  simp only [run, Function.iterate_succ_apply, flip]; exact congrArg _ h

theorem run_add (m n : ℕ) (a b : CCfg A B) (h : run f m a = some b) :
    run f (n + m) a = run f n b := by
  simp only [run, Function.iterate_add_apply] at h ⊢; rw [h]

abbrev t0 : Option (CΛ A B) := some (.inr (.inr 0))
abbrev t1 : Option (CΛ A B) := some (.inr (.inr 1))

theorem x0_nil (x : A.σ) (y : B.σ) (o) (S : CStk A B) (hS : S (.inl A.k₁) = []) :
    TM2.step (prog A B f) (⟨t0, (x, y, o), S⟩ : CCfg A B) = some ⟨t1, (x, y, none), S⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_nil, List.tail_nil, Option.map_none]
  simp [Function.update_eq_self_iff, hS]

theorem x0_cons (x : A.σ) (y : B.σ) (o) (S : CStk A B) (a) (L : List (A.Γ A.k₁))
    (hS : S (.inl A.k₁) = a :: L) :
    TM2.step (prog A B f) (⟨t0, (x, y, o), S⟩ : CCfg A B) = some ⟨t0, (x, y, some (f a)),
      Function.update (Function.update S (.inl A.k₁) L) (tmp A B) (f a :: S (tmp A B))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_cons, List.tail_cons, Option.map_some]
  simp [Function.update]

theorem xfer0 (L : List (A.Γ A.k₁)) : ∀ (x : A.σ) (y : B.σ) (o) (S : CStk A B),
    S (.inl A.k₁) = L →
    ∃ S', run f (L.length + 1) ⟨t0, (x, y, o), S⟩ = some ⟨t1, (x, y, none), S'⟩ ∧
      S' (.inl A.k₁) = [] ∧
      (S' (tmp A B) : List (B.Γ B.k₀)) = (L.map f).reverse ++ (S (tmp A B) : List (B.Γ B.k₀)) ∧
      ∀ s, s ≠ .inl A.k₁ → s ≠ tmp A B → S' s = S s := by
  induction L with
  | nil =>
    intro x y o S hS
    exact ⟨S, by rw [List.length_nil, run_succ f 0 _ _ (x0_nil f x y o S hS)]; rfl, hS, by simp,
      fun _ _ _ => rfl⟩
  | cons a L ih =>
    intro x y o S hS
    have hne : (Sum.inl A.k₁ : CK A B) ≠ tmp A B := by simp
    obtain ⟨S', hr, h1, h2, h3⟩ := ih x y (some (f a))
      (Function.update (Function.update S (.inl A.k₁) L) (tmp A B) (f a :: S (tmp A B)))
      (by simp [Function.update, hne])
    refine ⟨S', ?_, h1, ?_, fun s a1 a2 => ?_⟩
    · rw [List.length_cons, run_succ f _ _ _ (x0_cons f x y o S a L hS), hr]
    · rw [h2]; simp [Function.update]
    · rw [h3 s a1 a2]; simp [Function.update, a1, a2]

theorem x1_nil (x : A.σ) (y : B.σ) (o) (S : CStk A B) (hS : S (tmp A B) = []) :
    TM2.step (prog A B f) (⟨t1, (x, y, o), S⟩ : CCfg A B) =
      some ⟨some (.inr (.inl B.main)), (x, y, none), S⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_nil, List.tail_nil]
  simp [Function.update_eq_self_iff, hS]

theorem x1_cons (x : A.σ) (y : B.σ) (o) (S : CStk A B) (a : B.Γ B.k₀) (L : List (B.Γ B.k₀))
    (hS : (S (tmp A B) : List (B.Γ B.k₀)) = a :: L) :
    TM2.step (prog A B f) (⟨t1, (x, y, o), S⟩ : CCfg A B) = some ⟨t1, (x, y, some a),
      Function.update (Function.update S (tmp A B) L) (.inr (.inl B.k₀))
        (a :: (S (.inr (.inl B.k₀)) : List (B.Γ B.k₀)))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_cons, List.tail_cons]
  simp [Function.update]

theorem xfer1 (L : List (B.Γ B.k₀)) : ∀ (x : A.σ) (y : B.σ) (o) (S : CStk A B),
    (S (tmp A B) : List (B.Γ B.k₀)) = L →
    ∃ S', run f (L.length + 1) ⟨t1, (x, y, o), S⟩ =
        some ⟨some (.inr (.inl B.main)), (x, y, none), S'⟩ ∧
      S' (tmp A B) = [] ∧
      (S' (.inr (.inl B.k₀)) : List (B.Γ B.k₀)) = L.reverse ++ (S (.inr (.inl B.k₀)) : List (B.Γ B.k₀)) ∧
      ∀ s, s ≠ tmp A B → s ≠ .inr (.inl B.k₀) → S' s = S s := by
  induction L with
  | nil =>
    intro x y o S hS
    exact ⟨S, by rw [List.length_nil, run_succ f 0 _ _ (x1_nil f x y o S hS)]; rfl, hS, by simp,
      fun _ _ _ => rfl⟩
  | cons a L ih =>
    intro x y o S hS
    have hne : tmp A B ≠ (.inr (.inl B.k₀) : CK A B) := by simp
    obtain ⟨S', hr, h1, h2, h3⟩ := ih x y (some a)
      (Function.update (Function.update S (tmp A B) L) (.inr (.inl B.k₀))
        (a :: (S (.inr (.inl B.k₀)) : List (B.Γ B.k₀))))
      (by simp [Function.update, hne])
    refine ⟨S', ?_, h1, ?_, fun s a1 a2 => ?_⟩
    · rw [List.length_cons, run_succ f _ _ _ (x1_cons f x y o S a L hS), hr]
    · rw [h2]; simp [Function.update]
    · rw [h3 s a1 a2]; simp [Function.update, a1, a2]

/-! ## Initial and final configurations -/

theorem initList_self (M : FinTM2) (l : List (M.Γ M.k₀)) : (initList M l).stk M.k₀ = l := by
  simp [initList]

theorem initList_ne (M : FinTM2) (l : List (M.Γ M.k₀)) (k : M.K) (h : k ≠ M.k₀) :
    (initList M l).stk k = [] := by
  simp [initList, h]

theorem haltList_self (M : FinTM2) (l : List (M.Γ M.k₁)) : (haltList M l).stk M.k₁ = l := by
  simp [haltList]

theorem haltList_ne (M : FinTM2) (l : List (M.Γ M.k₁)) (k : M.K) (h : k ≠ M.k₁) :
    (haltList M l).stk k = [] := by
  simp [haltList, h]

theorem init_eq (l : List (A.Γ A.k₀)) :
    (initList (tm A B f) l : CCfg A B) = LA (B := B) (initList A l) := by
  simp only [LA, lA]
  refine TM2.Cfg.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, ?_⟩
  funext k
  rcases k with a | b | u
  · by_cases h : a = A.k₀
    · subst h; rw [show mA (fun _ => []) (initList A l).stk (.inl A.k₀) = (initList A l).stk A.k₀ from rfl,
        initList_self]
      exact initList_self (tm A B f) l
    · rw [show mA (fun _ => []) (initList A l).stk (.inl a) = (initList A l).stk a from rfl,
        initList_ne A l a h]
      exact initList_ne (tm A B f) l (.inl a) (by simpa [tm] using h)
  · exact initList_ne (tm A B f) l (.inr (.inl b)) (by simp [tm])
  · exact initList_ne (tm A B f) l (.inr (.inr u)) (by simp [tm])

theorem halt_eq (l : List (B.Γ B.k₁)) :
    LB (A := A) (haltList B l) = (haltList (tm A B f) l : CCfg A B) := by
  simp only [LB, lB]
  refine TM2.Cfg.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, ?_⟩
  funext k
  rcases k with a | b | u
  · exact (haltList_ne (tm A B f) l (.inl a) (by simp [tm])).symm
  · by_cases h : b = B.k₁
    · subst h
      rw [show mB (fun _ => []) (haltList B l).stk (.inr (.inl B.k₁)) = (haltList B l).stk B.k₁ from rfl,
        haltList_self]
      exact (haltList_self (tm A B f) l).symm
    · rw [show mB (fun _ => []) (haltList B l).stk (.inr (.inl b)) = (haltList B l).stk b from rfl,
        haltList_ne B l b h]
      exact (haltList_ne (tm A B f) l (.inr (.inl b)) (by simpa [tm] using h)).symm
  · exact (haltList_ne (tm A B f) l (.inr (.inr u)) (by simp [tm])).symm

/-! ## The composition theorem -/

/-- If `A` outputs `l'` on `l` within `m₁` steps and `B` outputs `l''` on `l'` (mapped by `f`)
within `m₂` steps, the composite outputs `l''` on `l` within `m₂ + (2|l'| + 2) + m₁` steps. -/
theorem compose (l : List (A.Γ A.k₀)) (l' : List (A.Γ A.k₁)) (l'' : List (B.Γ B.k₁)) (m₁ m₂ : ℕ)
    (hA : TM2OutputsInTime A l (some l') m₁) (hB : TM2OutputsInTime B (l'.map f) (some l'') m₂) :
    Nonempty (TM2OutputsInTime (tm A B f) l (some l'') (m₂ + (2 * l'.length + 2) + m₁)) := by
  -- phase A
  have rA : run f hA.steps (initList (tm A B f) l) = some (LA (haltList A l')) := by
    rw [init_eq]
    exact iter_lift _ _ _ (step_LA f) _ _ _ hA.evals_in_steps
  -- the configuration after A
  set S1 := mA (B := B) (fun _ => []) (haltList A l').stk with hS1
  have hLA : (LA (B := B) (haltList A l') : CCfg A B) = ⟨t0, (A.initialState, B.initialState, none), S1⟩ := rfl
  rw [hLA] at rA
  have h1k : S1 (.inl A.k₁) = l' := haltList_self A l'
  obtain ⟨S2, r2, h2k, h2t, h2o⟩ := xfer0 f l' A.initialState B.initialState none S1 h1k
  have h1t : (S1 (tmp A B) : List (B.Γ B.k₀)) = [] := rfl
  rw [h1t, List.append_nil] at h2t
  obtain ⟨S3, r3, h3t, h3b, h3o⟩ := xfer1 f _ A.initialState B.initialState none S2 h2t
  -- the configuration before B
  have hS3 : (⟨some (.inr (.inl B.main)), (A.initialState, B.initialState, none), S3⟩ : CCfg A B) =
      LB (initList B (l'.map f)) := by
    simp only [LB, lB]
    refine TM2.Cfg.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, ?_⟩
    funext k
    rcases k with a | b | u
    · rw [h3o _ (by simp) (by simp)]
      by_cases ha : a = A.k₁
      · subst ha; exact h2k
      · rw [h2o _ (by simpa using ha) (by simp)]; exact haltList_ne A l' a ha
    · show S3 (.inr (.inl b)) = (initList B (l'.map f)).stk b
      by_cases hb : b = B.k₀
      · subst hb
        rw [initList_self]
        have : (S2 (.inr (.inl B.k₀)) : List (B.Γ B.k₀)) = [] := by
          rw [h2o _ (by simp) (by simp)]; rfl
        rw [h3b, this]; simp
      · rw [h3o _ (by simp) (by simpa using hb), h2o _ (by simp) (by simp), initList_ne B _ b hb]; rfl
    · exact h3t
  rw [hS3] at r3
  -- phase B
  have rB : run f hB.steps (LB (A := A) (initList B (l'.map f))) = some (LB (haltList B l'')) :=
    iter_lift _ _ _ (step_LB f) _ _ _ hB.evals_in_steps
  rw [halt_eq f] at rB
  -- chain
  have r12 : run f ((l'.length + 1) + hA.steps) (initList (tm A B f) l) =
      some ⟨t1, (A.initialState, B.initialState, none), S2⟩ := by
    rw [run_add f _ _ _ _ rA]; exact r2
  have r123 : run f (((l'.map f).reverse.length + 1) + ((l'.length + 1) + hA.steps))
      (initList (tm A B f) l) = some (LB (initList B (l'.map f))) := by
    rw [run_add f _ _ _ _ r12]; exact r3
  have r1234 : run f (hB.steps + (((l'.map f).reverse.length + 1) + ((l'.length + 1) + hA.steps)))
      (initList (tm A B f) l) = some (haltList (tm A B f) l'') := by
    rw [run_add f _ _ _ _ r123]; exact rB
  refine ⟨⟨⟨_, r1234⟩, ?_⟩⟩
  have := hA.steps_le_m; have := hB.steps_le_m
  simp only [List.length_reverse, List.length_map]
  omega


/-! ## Composing computable functions -/

theorem outputsInTime_mono {M : FinTM2} {l : List (M.Γ M.k₀)} {o} {m m' : ℕ}
    (h : TM2OutputsInTime M l o m) (hm : m ≤ m') : Nonempty (TM2OutputsInTime M l o m') :=
  ⟨⟨h.toEvalsTo, h.steps_le_m.trans hm⟩⟩

/-- Composition of time-bounded `TM2` computable functions. The intermediate encoding has length
at most `len n` on inputs of length `n`, and the second machine's time bound is monotone. -/
theorem computable_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f₁ : α → β} {f₂ : β → γ}
    (h₁ : TM2ComputableInTime ea eb f₁) (h₂ : TM2ComputableInTime eb ec f₂)
    [Inhabited (h₂.tm.Γ h₂.tm.k₀)] (len : ℕ → ℕ)
    (hlen : ∀ a, (eb (f₁ a)).length ≤ len (ea a).length) (hmono : Monotone h₂.time) :
    ∃ h : TM2ComputableInTime ea ec (f₂ ∘ f₁),
      ∀ n, h.time n = h₂.time (len n) + (2 * len n + 2) + h₁.time n := by
  classical
  let g : h₁.tm.Γ h₁.tm.k₁ → h₂.tm.Γ h₂.tm.k₀ := h₂.inputAlphabet.symm ∘ h₁.outputAlphabet
  have key : ∀ a, Nonempty (TM2OutputsInTime (tm h₁.tm h₂.tm g)
      (List.map h₁.inputAlphabet.invFun (ea a))
      (some (List.map h₂.outputAlphabet.invFun (ec (f₂ (f₁ a)))))
      (h₂.time (len (ea a).length) + (2 * len (ea a).length + 2) + h₁.time (ea a).length)) := by
    intro a
    have hA := h₁.outputsFun a
    have hmap : (List.map h₁.outputAlphabet.invFun (eb (f₁ a))).map g =
        List.map h₂.inputAlphabet.invFun (eb (f₁ a)) := by
      simp [g, List.map_map, Function.comp_def]
    have hB := h₂.outputsFun (f₁ a)
    rw [← hmap] at hB
    obtain ⟨hc⟩ := compose g _ _ _ _ _ hA hB
    refine outputsInTime_mono hc ?_
    have h1 := hlen a
    have h2 := hmono h1
    simp only [List.length_map]
    omega
  refine ⟨⟨⟨tm h₁.tm h₂.tm g, h₁.inputAlphabet, h₂.outputAlphabet⟩,
    fun n => h₂.time (len n) + (2 * len n + 2) + h₁.time n,
    fun a => Classical.choice (key a)⟩, fun n => rfl⟩

end WeakETHBridge.Compose

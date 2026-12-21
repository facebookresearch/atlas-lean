/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Untyped.ApplicativeSimilarity
public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Untyped.LazyConvergence
public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Untyped.OmegaExamples

@[expose] public section

/-!
# Tests for lazy convergence and applicative similarity

Signature pins for every public declaration of `LazyConvergence` and `ApplicativeSimilarity`,
followed by kernel-checked examples at the name type `ℕ`, built from explicit evaluation
derivations and explicit simulation relations:

* `λx. Ω` is applicatively similar to `λx. x` but not conversely, so the two are not bisimilar;
* `K I Ω` evaluates to `I` without evaluating `Ω`, and `Ω` does not converge;
* `I I` reduces to `I` by call-by-name reduction and evaluates to `I`, in agreement with
  `eval_iff_cbn`;
* `Ω` is below `K`, `λx. Ω` and `λx. Ω x`, and neither `λx. Ω` nor `λx. Ω x` is below `Ω`: the
  η-expansion of `Ω` converges while `Ω` does not;
* `I K` is applicatively bisimilar to `K`;
* a free name is not similar to itself, and over the one-element name type `Unit` the term
  `λ. 1`, whose body refers past its binder, counts as closed but is not similar to itself, so the
  `HasFresh` hypotheses cannot be dropped.
-/

namespace CSLibExtTest.Languages.LambdaCalculus.LocallyNameless.Untyped.ApplicativeSimilarityTests

open Cslib (HasFresh)
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Untyped.OmegaExamples
open Cslib.LambdaCalculus.LocallyNameless.Untyped.LazyConvergence
open Cslib.LambdaCalculus.LocallyNameless.Untyped.ApplicativeSimilarity
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Signature pins: `LazyConvergence` -/

example {Var : Type} [DecidableEq Var] (M : Term Var) : Closed M ↔ M.LC ∧ M.fv = ∅ := Iff.rfl

example : ∀ {Var : Type} {M : Term Var}, abs M ⇓ abs M := @Eval.abs

example : ∀ {Var : Type} {M N P V : Term Var}, M ⇓ abs P → P ^ N ⇓ V → app M N ⇓ V :=
  @Eval.app

/-- `Eval` has exactly the two rules `Eval.abs` and `Eval.app`. -/
example {Var : Type} {M V : Term Var} (h : M ⇓ V) :
    (∃ M', M = abs M' ∧ V = abs M') ∨
      ∃ M₁ N₁ P, M = app M₁ N₁ ∧ M₁ ⇓ abs P ∧ P ^ N₁ ⇓ V := by
  cases h with
  | abs => exact Or.inl ⟨_, rfl, rfl⟩
  | app h₁ h₂ => exact Or.inr ⟨_, _, _, rfl, h₁, h₂⟩

example {Var : Type} (M : Term Var) : Converges M ↔ ∃ V, M ⇓ V := Iff.rfl

example : ∀ {Var : Type} {M V : Term Var}, M ⇓ V → V.IsAbs := @Eval.isAbs

example : ∀ {Var : Type} {M V : Term Var}, abs M ⇓ V ↔ V = abs M := @eval_abs_iff

example : ∀ {Var : Type} {M V V' : Term Var}, M ⇓ V → M ⇓ V' → V = V' := @Eval.deterministic

example : ∀ {Var : Type} [HasFresh Var] [DecidableEq Var] {M P : Term Var},
    Closed (abs M) → Closed P → Closed (M ^ P) := @closed_open

example : ∀ {Var : Type} [HasFresh Var] [DecidableEq Var] {M V : Term Var},
    Closed M → M ⇓ V → Closed V := @Eval.closed

example : ∀ {Var : Type} [DecidableEq Var] {M N : Term Var},
    Closed (app M N) ↔ Closed M ∧ Closed N := @closed_app_iff

example : ∀ {Var : Type} [HasFresh Var] [DecidableEq Var] {M V : Term Var},
    Closed M → (M ⇓ V ↔ (M ↠ₙ V ∧ V.IsAbs)) := @eval_iff_cbn

example : ∀ {Var : Type}, ¬ Converges (Omega : Term Var) := @not_converges_Omega

/-! ### Signature pins: `ApplicativeSimilarity` -/

/-- The simulation condition, unfolded. -/
example {Var : Type} [DecidableEq Var] (R : Term Var → Term Var → Prop) (M N : Term Var) :
    simOp R M N ↔ Closed M ∧ Closed N ∧
      ∀ M', M ⇓ abs M' → ∃ N', N ⇓ abs N' ∧ ∀ P, Closed P → R (M' ^ P) (N' ^ P) :=
  Iff.rfl

example {Var : Type} [DecidableEq Var] (R : Term Var → Term Var → Prop) (M N : Term Var) :
    SimCond R M N ↔ Closed M ∧ Closed N ∧
      ∀ M', M ⇓ abs M' → ∃ N', N ⇓ abs N' ∧ ∀ P, Closed P → R (M' ^ P) (N' ^ P) :=
  Iff.rfl

example : ∀ {Var : Type} [DecidableEq Var], Monotone (SimCond (Var := Var)) := @simCond_mono

example {Var : Type} [DecidableEq Var] (R : Term Var → Term Var → Prop) (M N : Term Var) :
    simOp R M N ↔ SimCond R M N := Iff.rfl

example {Var : Type} [DecidableEq Var] (R : Term Var → Term Var → Prop) :
    IsAppSimulation R ↔ R ≤ simOp R := Iff.rfl

example {Var : Type} [DecidableEq Var] : AppSimilar (Var := Var) = simOp.gfp := rfl

example {Var : Type} [DecidableEq Var] (M N : Term Var) : M ≲ N ↔ AppSimilar M N := Iff.rfl

/-- The bisimulation condition, unfolded. -/
example {Var : Type} [DecidableEq Var] (R : Term Var → Term Var → Prop) (M N : Term Var) :
    bisimOp R M N ↔ simOp R M N ∧ simOp (flip R) N M :=
  Iff.rfl

example {Var : Type} [DecidableEq Var] (R : Term Var → Term Var → Prop) (M N : Term Var) :
    BisimCond R M N ↔ simOp R M N ∧ simOp (flip R) N M := Iff.rfl

example : ∀ {Var : Type} [DecidableEq Var], Monotone (BisimCond (Var := Var)) :=
  @bisimCond_mono

example {Var : Type} [DecidableEq Var] (R : Term Var → Term Var → Prop) (M N : Term Var) :
    bisimOp R M N ↔ BisimCond R M N := Iff.rfl

example {Var : Type} [DecidableEq Var] (R : Term Var → Term Var → Prop) :
    IsAppBisimulation R ↔ R ≤ bisimOp R := Iff.rfl

example {Var : Type} [DecidableEq Var] : AppBisimilar (Var := Var) = bisimOp.gfp := rfl

example {Var : Type} [DecidableEq Var] (M N : Term Var) : M ≃ N ↔ AppBisimilar M N := Iff.rfl

example : ∀ {Var : Type} [DecidableEq Var] {M N : Term Var},
    M ≲ N ↔ simOp AppSimilar M N := @appSimilar_iff

example : ∀ {Var : Type} [DecidableEq Var] {R : Term Var → Term Var → Prop},
    IsAppSimulation R → R ≤ AppSimilar := @IsAppSimulation.le_appSimilar

example : ∀ {Var : Type} [DecidableEq Var], IsAppSimulation (AppSimilar (Var := Var)) :=
  @isAppSimulation_appSimilar

example : ∀ {Var : Type} [HasFresh Var] [DecidableEq Var] {M : Term Var},
    Closed M → M ≲ M := @appSimilar_refl

example : ∀ {Var : Type} [DecidableEq Var] {M N P : Term Var},
    M ≲ N → N ≲ P → M ≲ P := @appSimilar_trans

example : ∀ {Var : Type} [DecidableEq Var] {M N : Term Var},
    M ≲ N → Closed M ∧ Closed N := @appSimilar_closed

example : ∀ {Var : Type} [DecidableEq Var] {M N : Term Var},
    M ≃ N ↔ bisimOp AppBisimilar M N := @appBisimilar_iff

example : ∀ {Var : Type} [DecidableEq Var] {R : Term Var → Term Var → Prop},
    IsAppBisimulation R → R ≤ AppBisimilar := @IsAppBisimulation.le_appBisimilar

example : ∀ {Var : Type} [HasFresh Var] [DecidableEq Var] {M : Term Var},
    Closed M → M ≃ M := @appBisimilar_refl

example : ∀ {Var : Type} [DecidableEq Var] {M N : Term Var}, M ≃ N → N ≃ M :=
  @appBisimilar_symm

example : ∀ {Var : Type} [DecidableEq Var] {M N P : Term Var},
    M ≃ N → N ≃ P → M ≃ P := @appBisimilar_trans

example : ∀ {Var : Type} [DecidableEq Var] {M N : Term Var},
    M ≃ N ↔ M ≲ N ∧ N ≲ M := @appBisimilar_iff_appSimilar

example : ∀ {Var : Type} [DecidableEq Var] {M N : Term Var},
    Closed M → Closed N → ¬ Converges M → M ≲ N := @appSimilar_of_not_converges

example : ∀ {Var : Type} [HasFresh Var] [DecidableEq Var] {M N : Term Var},
    Closed M → Closed N → (∀ V, M ⇓ V → N ⇓ V) → M ≲ N := @appSimilar_of_eval_imp

/-! ### Closed test terms -/

/-- A term over `ℕ` is closed when its local-closure check succeeds and it has no free names. -/
private theorem closed_mk {M : Term ℕ} (hlc : LcAt 0 M = true) (hfv : M.fv = ∅) : Closed M :=
  ⟨(lcAt_iff_LC M).mp hlc, hfv⟩

private theorem closed_Omega : Closed (Omega : Term ℕ) := closed_mk rfl rfl

private theorem closed_abs_Omega : Closed (abs Omega : Term ℕ) := closed_mk rfl rfl

private theorem closed_I : Closed (I : Term ℕ) := closed_mk rfl rfl

private theorem closed_K : Closed (K : Term ℕ) := closed_mk rfl rfl

private theorem closed_II : Closed (app I I : Term ℕ) := closed_mk rfl rfl

private theorem closed_IK : Closed (app I K : Term ℕ) := closed_mk rfl rfl

private theorem closed_eta_Omega : Closed (abs (app Omega (bvar 0)) : Term ℕ) := closed_mk rfl rfl

/-! ### `λx. Ω` is similar to `λx. x`, not conversely -/

/-- `λx. Ω ≲ λx. x`, by the simulation `{(λx. Ω, λx. x)} ∪ {(Ω, P) ∣ P closed}`: instantiating
the body of `λx. Ω` gives `Ω`, instantiating the body of `λx. x` gives the closed argument, and `Ω`
never converges. -/
theorem abs_Omega_appSimilar_I : (abs Omega : Term ℕ) ≲ I := by
  have hR : IsAppSimulation fun M N : Term ℕ =>
      (M = abs Omega ∧ N = I) ∨ (M = Omega ∧ Closed N) := by
    rintro M N (⟨rfl, rfl⟩ | ⟨rfl, hN⟩)
    · refine ⟨closed_abs_Omega, closed_I, fun M' h => ?_⟩
      cases h
      exact ⟨bvar 0, Eval.abs, fun P hP => Or.inr ⟨rfl, hP⟩⟩
    · exact ⟨closed_Omega, hN, fun M' h => absurd ⟨_, h⟩ not_converges_Omega⟩
  exact hR.le_appSimilar _ _ (Or.inl ⟨rfl, rfl⟩)

/-- `λx. x` is not below `λx. Ω`: instantiating both bodies with `I` would give `I ≲ Ω`, but `I`
converges and `Ω` does not. -/
theorem not_I_appSimilar_abs_Omega : ¬ (I : Term ℕ) ≲ abs Omega := by
  intro h
  obtain ⟨-, -, h⟩ := appSimilar_iff.mp h
  obtain ⟨N', hN', hP⟩ := h (bvar 0) Eval.abs
  cases hN'
  obtain ⟨-, -, h'⟩ := appSimilar_iff.mp (hP I closed_I)
  obtain ⟨N'', hN'', -⟩ := h' (bvar 0) Eval.abs
  exact not_converges_Omega ⟨_, hN''⟩

/-- `λx. Ω` and `λx. x` are not bisimilar: the converse half of a bisimulation would relate `Ω`
to the closed argument `I`, which converges while `Ω` does not. -/
theorem not_abs_Omega_appBisimilar_I : ¬ (abs Omega : Term ℕ) ≃ I := by
  intro h
  obtain ⟨-, -, -, h⟩ := appBisimilar_iff.mp h
  obtain ⟨N', hN', hP⟩ := h (bvar 0) Eval.abs
  cases hN'
  have h₂ : (Omega : Term ℕ) ≃ I := hP I closed_I
  obtain ⟨-, -, -, h₄⟩ := appBisimilar_iff.mp h₂
  obtain ⟨N'', hN'', -⟩ := h₄ (bvar 0) Eval.abs
  exact not_converges_Omega ⟨_, hN''⟩

/-- The same through `appBisimilar_iff_appSimilar`. -/
example : ¬ (abs Omega : Term ℕ) ≃ I := fun h =>
  not_I_appSimilar_abs_Omega (appBisimilar_iff_appSimilar.mp h).2

/-! ### Evaluation -/

/-- `K I Ω` evaluates to `I` without evaluating `Ω`: `K I` evaluates to `λ. I`, whose body
discards the argument. -/
theorem KIOmega_eval_I : (app (app K I) Omega : Term ℕ) ⇓ I :=
  Eval.app (Eval.app Eval.abs Eval.abs) Eval.abs

example : ¬ Converges (Omega : Term ℕ) := not_converges_Omega

example (M : Term ℕ) : abs M ⇓ abs M := Eval.abs

/-- Every value of `K I Ω` is `I`. -/
example (V : Term ℕ) (h : app (app K I) Omega ⇓ V) : V = I :=
  Eval.deterministic h KIOmega_eval_I

/-! ### Evaluation and call-by-name reduction -/

/-- `I I` reduces to `I` in one call-by-name step. -/
theorem II_cbn_I : (app I I : Term ℕ) ↠ₙ I :=
  Relation.ReflTransGen.single (CBN.base (Beta.beta I_lc I_lc))

/-- `I I` evaluates to `I`. -/
theorem II_eval_I : (app I I : Term ℕ) ⇓ I := Eval.app Eval.abs Eval.abs

example : (app I I : Term ℕ) ⇓ I := (eval_iff_cbn closed_II).mpr ⟨II_cbn_I, IsAbs.abs _⟩

example : (app I I : Term ℕ) ↠ₙ I := ((eval_iff_cbn closed_II).mp II_eval_I).1

/-! ### `Ω` is least, and convergence is observed -/

/-- `Ω` is below every closed term, by the simulation `{(Ω, N)}`, which holds vacuously since `Ω`
does not converge. -/
private theorem Omega_appSimilar {N : Term ℕ} (hN : Closed N) : (Omega : Term ℕ) ≲ N := by
  have hR : IsAppSimulation fun M N' : Term ℕ => M = Omega ∧ N' = N := by
    rintro M N' ⟨rfl, rfl⟩
    exact ⟨closed_Omega, hN, fun M' h => absurd ⟨_, h⟩ not_converges_Omega⟩
  exact hR.le_appSimilar _ _ ⟨rfl, rfl⟩

/-- `Ω ≲ K`. -/
theorem Omega_appSimilar_K : (Omega : Term ℕ) ≲ K := Omega_appSimilar closed_K

/-- `Ω ≲ λx. Ω`. -/
theorem Omega_appSimilar_abs_Omega : (Omega : Term ℕ) ≲ abs Omega :=
  Omega_appSimilar closed_abs_Omega

/-- `Ω ≲ K` through `appSimilar_of_not_converges`. -/
example : (Omega : Term ℕ) ≲ K :=
  appSimilar_of_not_converges closed_Omega closed_K not_converges_Omega

/-- `λx. Ω` is not below `Ω`: it converges, and `Ω` does not. -/
theorem not_abs_Omega_appSimilar_Omega : ¬ (abs Omega : Term ℕ) ≲ Omega := by
  intro h
  obtain ⟨-, -, h⟩ := appSimilar_iff.mp h
  obtain ⟨N', hN', -⟩ := h Omega Eval.abs
  exact not_converges_Omega ⟨_, hN'⟩

/-! ### The η-expansion of `Ω` -/

/-- `λx. Ω x`, the η-expansion of `Ω`, is not below `Ω`: it converges, and `Ω` does not. -/
theorem not_eta_Omega_appSimilar_Omega : ¬ (abs (app Omega (bvar 0)) : Term ℕ) ≲ Omega := by
  intro h
  obtain ⟨-, -, h⟩ := appSimilar_iff.mp h
  obtain ⟨N', hN', -⟩ := h _ Eval.abs
  exact not_converges_Omega ⟨_, hN'⟩

/-- `Ω ≲ λx. Ω x`. -/
theorem Omega_appSimilar_eta_Omega : (Omega : Term ℕ) ≲ abs (app Omega (bvar 0)) :=
  Omega_appSimilar closed_eta_Omega

/-- So `Ω` and its η-expansion are not bisimilar. -/
example : ¬ (Omega : Term ℕ) ≃ abs (app Omega (bvar 0)) := fun h =>
  not_eta_Omega_appSimilar_Omega (appBisimilar_iff_appSimilar.mp h).2

/-! ### `I K` is bisimilar to `K` -/

/-- `I K` evaluates to `K`. -/
private theorem IK_eval_K : (app I K : Term ℕ) ⇓ K := Eval.app Eval.abs Eval.abs

/-- Every value of `I K` is `K`. -/
private theorem eq_K_of_IK_eval {V : Term ℕ} (h : app I K ⇓ V) : V = K := by
  cases h with
  | app h₁ h₂ =>
    cases h₁
    cases h₂
    rfl

/-- `I K ≃ K`: the two terms have the same values. -/
theorem IK_appBisimilar_K : (app I K : Term ℕ) ≃ K :=
  appBisimilar_iff_appSimilar.mpr
    ⟨appSimilar_of_eval_imp closed_IK closed_K fun V h => by
        obtain rfl := eq_K_of_IK_eval h
        exact Eval.abs,
      appSimilar_of_eval_imp closed_K closed_IK fun V h => by
        cases h
        exact IK_eval_K⟩

/-! ### Closedness -/

/-- A free name is not similar to itself: similarity relates closed terms only. -/
theorem not_fvar_appSimilar_fvar : ¬ (fvar 0 : Term ℕ) ≲ fvar 0 := by
  intro h
  obtain ⟨⟨-, hfv⟩, -, -⟩ := appSimilar_iff.mp h
  exact Finset.singleton_ne_empty 0 hfv

/-- Over the one-element name type `Unit`, the term `λ. 1` counts as closed: its local closure
asks for a name outside `{()}`, so the condition holds vacuously. -/
theorem closed_abs_bvar_one_unit : Closed (abs (bvar 1) : Term Unit) :=
  ⟨LC.abs {()} _ fun _ hx => absurd (Finset.mem_singleton_self _) hx, rfl⟩

/-- Over `Unit`, `λ. 1` is not similar to itself: instantiating its body with any closed term
gives `bvar 1`, which is not closed. So `appSimilar_refl` needs `HasFresh Var`. -/
theorem not_abs_bvar_one_appSimilar_unit : ¬ (abs (bvar 1) : Term Unit) ≲ abs (bvar 1) := by
  intro h
  obtain ⟨-, -, h⟩ := appSimilar_iff.mp h
  obtain ⟨N', hN', hP⟩ := h (bvar 1) Eval.abs
  cases hN'
  obtain ⟨⟨hlc, -⟩, -, -⟩ := appSimilar_iff.mp (hP _ closed_abs_bvar_one_unit)
  cases hlc

end CSLibExtTest.Languages.LambdaCalculus.LocallyNameless.Untyped.ApplicativeSimilarityTests

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Analysis.Matrix.DeterminantDerivative

/-!
# Matrix functions with analytic entries

Inverses and entrywise derivatives of matrix functions of one complex variable, with
differentiability and analyticity taken entry by entry.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open Filter
open scoped Topology Matrix

variable {r : ℕ} {P Q : ℂ → Matrix (Fin r) (Fin r) ℂ} {a : ℂ}

/-- The inverse of a holomorphic invertible matrix function is holomorphic. -/
theorem differentiableAt_inv {A : ℂ → Matrix (Fin r) (Fin r) ℂ} {z : ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun w => A w i j) z) (hdet : (A z).det ≠ 0) (i j : Fin r) :
    DifferentiableAt ℂ (fun w => (A w)⁻¹ i j) z := by
  have h : (fun w => (A w)⁻¹ i j) = fun w => ((A w).det)⁻¹ * (A w).adjugate i j := by
    funext w
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [h]
  refine ((DifferentiableAt.matrix_det hA).inv hdet).mul ?_
  simp only [Matrix.adjugate_apply]
  refine DifferentiableAt.matrix_det fun k l => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hA k l

/-- The entries of a matrix function are analytic at a point. -/
def EntriesAnalyticAt (P : ℂ → Matrix (Fin r) (Fin r) ℂ) (a : ℂ) : Prop :=
  ∀ i j, AnalyticAt ℂ (fun z => P z i j) a

/-- Products have analytic entries. -/
theorem EntriesAnalyticAt.mul (hP : EntriesAnalyticAt P a) (hQ : EntriesAnalyticAt Q a) :
    EntriesAnalyticAt (fun z => P z * Q z) a := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hP i k).mul (hQ k j)

/-- Sums have analytic entries. -/
theorem EntriesAnalyticAt.add (hP : EntriesAnalyticAt P a) (hQ : EntriesAnalyticAt Q a) :
    EntriesAnalyticAt (fun z => P z + Q z) a := fun i j => (hP i j).add (hQ i j)

/-- Differences have analytic entries. -/
theorem EntriesAnalyticAt.sub (hP : EntriesAnalyticAt P a) (hQ : EntriesAnalyticAt Q a) :
    EntriesAnalyticAt (fun z => P z - Q z) a := fun i j => (hP i j).sub (hQ i j)

/-- Multiples by an analytic function have analytic entries. -/
theorem EntriesAnalyticAt.smul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a) (hP : EntriesAnalyticAt P a) :
    EntriesAnalyticAt (fun z => f z • P z) a := fun i j => hf.mul (hP i j)

/-- Constant matrices have analytic entries. -/
theorem entriesAnalyticAt_const (M : Matrix (Fin r) (Fin r) ℂ) (a : ℂ) :
    EntriesAnalyticAt (fun _ => M) a := fun _ _ => analyticAt_const

private theorem eventually_differentiableAt (hP : EntriesAnalyticAt P a) :
    ∀ᶠ z in 𝓝 a, ∀ i j, DifferentiableAt ℂ (fun w => P w i j) z := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  exact fun j => Complex.analyticAt_iff_eventually_differentiableAt.1 (hP i j)

/-- The inverse of an invertible matrix function has analytic entries. -/
theorem EntriesAnalyticAt.inv (hP : EntriesAnalyticAt P a) (hdet : (P a).det ≠ 0) :
    EntriesAnalyticAt (fun z => (P z)⁻¹) a := fun i j => by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hd : ∀ᶠ z in 𝓝 a, (P z).det ≠ 0 :=
    (DifferentiableAt.matrix_det fun i j =>
      (hP i j).differentiableAt).continuousAt.eventually_ne hdet
  filter_upwards [eventually_differentiableAt hP, hd] with z hz hzd
  exact differentiableAt_inv hz hzd i j

/-- The entrywise derivative. -/
def derivEntries (P : ℂ → Matrix (Fin r) (Fin r) ℂ) (z : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => deriv (fun w => P w i j) z

/-- The entrywise derivative has analytic entries. -/
theorem EntriesAnalyticAt.deriv (hP : EntriesAnalyticAt P a) :
    EntriesAnalyticAt (derivEntries P) a := fun i j => (hP i j).deriv

/-- Entries that are holomorphic on an open set are analytic at its points. -/
theorem entriesAnalyticAt_of_differentiableOn {U : Set ℂ} (hU : IsOpen U)
    (hP : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) U) {a : ℂ} (ha : a ∈ U) :
    EntriesAnalyticAt P a := fun i j => (hP i j).analyticAt (hU.mem_nhds ha)

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

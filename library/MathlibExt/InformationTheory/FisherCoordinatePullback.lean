/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace InformationTheory

open Finset Matrix Real

/-- **Fisher information transforms by the Jacobian on both sides.**
For a differentiable family of strictly positive masses on a finite alphabet and a
differentiable change of real coordinates, write $A$ for the Jacobian at the new parameter.
In finite dimension the new Fisher matrix equals $A^T J A$, where $J$ is the original
matrix of expected products of log-mass derivatives at the corresponding point. Thus its
Jeffreys density, the square root of the absolute determinant, gains the factor $|\det A|$.
Both coordinate spaces have the same finite dimension; invertibility is unnecessary for
these pointwise identities, which also hold for unnormalized positive weights.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.6, Remark 2.3, (2.35), pp. 39–40, gives the Fisher matrix transformation
for smooth invertible reparametrizations. Remark 13.4, p. 253, explains Jeffreys prior
invariance. This formalization proves the pointwise matrix and determinant identities even for
singular Jacobians and unnormalized positive weights.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fisher_coordinate_pullback {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : (J → ℝ) → X → ℝ) (φ : (J → ℝ) → (J → ℝ)) (t : J → ℝ)
    (pos : ∀ x, 0 < p (φ t) x) (dp : ∀ x, DifferentiableAt ℝ (fun u => p u x) (φ t))
    (df : DifferentiableAt ℝ φ t) :
    let e := fun j : J => Pi.single j (1 : ℝ)
    let A : Matrix J J ℝ := of fun i j => (fderiv ℝ φ t (e j)) i
    let score := fun (g : (J → ℝ) → X → ℝ) u x j => fderiv ℝ (fun v => log (g v x)) u (e j)
    let F := fun g u => of (fun i j => ∑ x, g u x * score g u x i * score g u x j)
    F (fun v => p (φ v)) t = A.transpose * F p (φ t) * A ∧
      √|(F (fun v => p (φ v)) t).det| = |A.det| * √|(F p (φ t)).det| := by
  classical
  intro e A score F
  have col j : fderiv ℝ φ t (e j) = ∑ i, A i j • e i := by
    funext k; simp [A,e,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  have chain x j : score (fun v => p (φ v)) t x j = ∑ i, A i j*score p (φ t) x i := by
    let g := fun v => log (p v x)
    have gd : DifferentiableAt ℝ g (φ t) := (dp x).log (pos x).ne'
    change (fderiv ℝ (g ∘ φ) t) (e j) = _
    rw [fderiv_comp t gd df,ContinuousLinearMap.comp_apply,col,map_sum]; simp [score,g,smul_eq_mul]
  have pull : F (fun v => p (φ v)) t = A.transpose * F p (φ t) * A := by
    ext i j; dsimp only [F,of_apply]; simp_rw [chain]; rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,transpose_apply,of_apply,mul_sum,sum_mul]
    rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]; apply sum_congr rfl; intro l _
    apply sum_congr rfl; intro x _; ring
  refine ⟨pull,?_⟩; rw [pull,det_mul,det_mul,det_transpose]
  rw [show A.det*(F p (φ t)).det*A.det=A.det^2*(F p (φ t)).det by ring,
    abs_mul,abs_of_nonneg (sq_nonneg _),sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]

end InformationTheory

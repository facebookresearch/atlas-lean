/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

/-!
# Stationary iterations from matrix splittings

The nonsingular splitting of a square matrix defines an affine step in `splittingStep`.
The fixed-point and limit results apply also to `jacobiStep`, `gaussSeidelStep` and
`sorStep`. These specialize the same construction rather than defining new notions
of iteration. `strictLowerPart` retains the signs of the entries of `A`, so it is
`-E` in the convention `A = D - E - F`. The `gaussSeidelPreconditioner` adds that
part to the diagonal; `sorPreconditioner` first divides the diagonal by the real
relaxation parameter mapped into the coefficient field.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., §§4.1.2 and 4.2.
* J. W. Demmel, Math 221, Fall 2024, Lecture 12, *Splitting Methods*.
-/

@[expose] public section

namespace Matrix

/-- **Affine step from a pair of matrices.** For square matrices `M`, `N` over a field and
vectors `b`, `x`, this is `M⁻¹ N x + M⁻¹ b`, that is `(M⁻¹ * N).mulVec x + (M⁻¹).mulVec b`.
Nothing is assumed about `M` or `N`: `M⁻¹` is Mathlib's matrix inverse, which is `0` when `M`
is not invertible, and then the step sends every `x` to `0`.

If `M` is invertible and `A = M - N`, a fixed point of this step solves `A x = b`.

For `A = D - E - F`, where `D` is the diagonal of `A` and `-E`, `-F` are its strictly lower
and upper parts, the Jacobi, Gauss–Seidel and SOR steps are this step with `N = M - A` and
`M = D`, `M = D - E` and `M = D / ω - E`, respectively. Each such `M` is invertible when every
diagonal entry of `A` is nonzero and, for SOR, the real relaxation parameter `ω` is nonzero.

See Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., §§4.1.2 and 4.2, and
J. W. Demmel, Math 221, Fall 2024, Lecture 12, *Splitting Methods*. -/
noncomputable def splittingStep {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    (M N : Matrix ι ι 𝕜) (b x : ι → 𝕜) : ι → 𝕜 :=
  (M⁻¹ * N).mulVec x + (M⁻¹).mulVec b

section Field

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
variable {A M N : Matrix ι ι 𝕜} {b x y : ι → 𝕜}

/-- **Iteration matrix of a splitting.** For `A = M - N` with nonsingular `M`,
`M⁻¹ * N` equals `1 - M⁻¹ * A`. -/
lemma splitting_iterationMatrix_eq (hA : A = M - N) (hM : IsUnit M.det) :
    M⁻¹ * N = 1 - M⁻¹ * A := by
  rw [hA, mul_sub, nonsing_inv_mul M hM, sub_sub_cancel]

/-- A splitting step can be performed by solving `M y = N x + b`. -/
lemma splittingStep_eq_iff_mulVec_eq (hM : IsUnit M.det) :
    splittingStep M N b x = y ↔ M.mulVec y = N.mulVec x + b := by
  have hinj := mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr hM)
  rw [← hinj.eq_iff, splittingStep, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    ← mul_assoc, mul_nonsing_inv M hM, one_mul, one_mulVec, eq_comm]

/-- **Preconditioned fixed-point equation.** A fixed point of the splitting step solves
`M⁻¹ A x = M⁻¹ b`, and conversely. -/
lemma splittingStep_eq_self_iff_preconditioned (hA : A = M - N) (hM : IsUnit M.det) :
    splittingStep M N b x = x ↔ (M⁻¹ * A).mulVec x = (M⁻¹).mulVec b := by
  rw [splittingStep, splitting_iterationMatrix_eq hA hM, sub_mulVec, one_mulVec,
    sub_add_eq_add_sub, sub_eq_iff_eq_add]
  exact ⟨fun h ↦ (add_left_cancel h).symm, fun h ↦ congrArg (x + ·) h.symm⟩

/-- **Fixed points solve the original system.** For a nonsingular splitting, the fixed
points of the step are exactly the solutions of `A x = b`. -/
lemma splittingStep_eq_self_iff (hA : A = M - N) (hM : IsUnit M.det) :
    splittingStep M N b x = x ↔ A.mulVec x = b := by
  rw [splittingStep_eq_iff_mulVec_eq hM, hA, sub_mulVec, sub_eq_iff_eq_add, add_comm b]

section Topology

open Filter
open scoped Topology

variable [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]

/-- The splitting step is continuous in the current iterate, with `M`, `N` and `b` fixed. -/
lemma continuous_splittingStep (M N : Matrix ι ι 𝕜) (b : ι → 𝕜) :
    Continuous (splittingStep M N b) :=
  (continuous_const.matrix_mulVec continuous_id).add continuous_const

/-- **Limit of a splitting iteration.** If the iterates converge, their limit solves
`A x = b`. This does not assert that the iterates converge. -/
lemma mulVec_eq_of_tendsto_splittingStep [T2Space 𝕜] (hA : A = M - N) (hM : IsUnit M.det)
    {u : ℕ → ι → 𝕜} (hu : ∀ k, u (k + 1) = splittingStep M N b (u k))
    (hlim : Tendsto u atTop (𝓝 x)) : A.mulVec x = b := by
  have hnext : Tendsto (fun k => u (k + 1)) atTop (𝓝 x) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hstep : Tendsto (fun k => splittingStep M N b (u k)) atTop (𝓝 (splittingStep M N b x)) :=
    (continuous_splittingStep M N b).continuousAt.tendsto.comp hlim
  exact (splittingStep_eq_self_iff hA hM).mp
    (tendsto_nhds_unique (hstep.congr fun k ↦ (hu k).symm) hnext)

end Topology

/-- The Jacobi preconditioner `M = D`, the diagonal of `A`, is nonsingular when the
entries of the diagonal are nonzero. -/
lemma isUnit_det_jacobiPreconditioner (hA : ∀ i, A i i ≠ 0) :
    IsUnit (diagonal A.diag).det := by
  rw [isUnit_iff_ne_zero, det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hA i

/-- **Jacobi iteration.** The step for `A x = b` is `splittingStep D (D - A) b x`,
where `D = diagonal A.diag`. Thus it sends `x` to `(D⁻¹ * (D - A)).mulVec x + (D⁻¹).mulVec b`.
There is no nonsingularity hypothesis: Mathlib's matrix inverse is zero for singular `D`,
so the step is then the zero vector, not a componentwise Jacobi sweep.

Source: [Y. Saad, *Iterative Methods for Sparse Linear Systems*
(2nd ed., §4.1, (4.4)–(4.5), pp. 106–107; §4.1.2, (4.21)–(4.24), p. 113)][saad2003iterative]. -/
noncomputable def jacobiStep (A : Matrix ι ι 𝕜) (b x : ι → 𝕜) : ι → 𝕜 :=
  splittingStep (diagonal A.diag) (diagonal A.diag - A) b x

end Field

def strictLowerPart {ι R : Type*} [LT ι] [DecidableLT ι] [Zero R]
    (A : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if j < i then A i j else 0

section Ordered

variable {ι 𝕜 : Type*} [LinearOrder ι] [Field 𝕜]

/-- A matrix is the sum of its diagonal, strictly lower, and strictly upper parts.
In the splitting convention `A = D - E - F` the last two parts are `-E` and `-F`. -/
lemma eq_diagonal_add_strictLowerPart_add_transpose (A : Matrix ι ι 𝕜) :
    A = diagonal A.diag + A.strictLowerPart + (Aᵀ).strictLowerPartᵀ := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [strictLowerPart, hij, hij.ne, hij.not_gt]
  · simp [strictLowerPart]
  · simp [strictLowerPart, hji, hji.ne', hji.not_gt]

variable [Fintype ι] {A : Matrix ι ι 𝕜}

private lemma isUnit_det_diagonal_add_strictLowerPart (A : Matrix ι ι 𝕜) {d : ι → 𝕜}
    (hd : ∀ i, d i ≠ 0) : IsUnit (diagonal d + A.strictLowerPart).det := by
  have hL : (diagonal d + A.strictLowerPart).IsLowerTriangular := by
    intro i j hij
    have h : i < j := hij
    simp [strictLowerPart, h.ne, h.not_gt]
  rw [isUnit_iff_ne_zero, hL.det_ne_zero_iff]
  simpa [Matrix.diag_apply, strictLowerPart] using hd

def gaussSeidelPreconditioner (A : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  diagonal A.diag + A.strictLowerPart

/-- The Gauss–Seidel preconditioner is nonsingular when the diagonal of `A` is nonzero
entry by entry. -/
lemma isUnit_det_gaussSeidelPreconditioner (hA : ∀ i, A i i ≠ 0) :
    IsUnit A.gaussSeidelPreconditioner.det :=
  isUnit_det_diagonal_add_strictLowerPart A hA

/-- **Gauss–Seidel iteration.** The step for `A x = b` is `splittingStep M (M - A) b x`,
where `M = diagonal A.diag + A.strictLowerPart = D - E` in the convention `A = D - E - F`.
The strict lower part retains `A i j` when `j < i`, so the step depends on the order on `ι`.
There is no nonsingularity hypothesis: Mathlib's matrix inverse is zero for singular `M`,
so the step is then the zero vector, not a componentwise Gauss–Seidel sweep.

Source: [Y. Saad, *Iterative Methods for Sparse Linear Systems*
(2nd ed., §4.1, (4.6)–(4.8), p. 107; §4.1.2, (4.21)–(4.23), (4.25), p. 113)][saad2003iterative]. -/
noncomputable def gaussSeidelStep (A : Matrix ι ι 𝕜) (b x : ι → 𝕜) : ι → 𝕜 :=
  splittingStep A.gaussSeidelPreconditioner (A.gaussSeidelPreconditioner - A) b x

variable [Algebra ℝ 𝕜]

noncomputable def sorPreconditioner (A : Matrix ι ι 𝕜) (ω : ℝ) : Matrix ι ι 𝕜 :=
  diagonal (fun i ↦ A.diag i / algebraMap ℝ 𝕜 ω) + A.strictLowerPart

/-- The SOR preconditioner is nonsingular for any nonzero real relaxation parameter
when every diagonal entry of `A` is nonzero. -/
lemma isUnit_det_sorPreconditioner (hA : ∀ i, A i i ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    IsUnit (A.sorPreconditioner ω).det :=
  isUnit_det_diagonal_add_strictLowerPart A fun i ↦
    div_ne_zero (hA i) ((map_ne_zero (algebraMap ℝ 𝕜)).mpr hω)

noncomputable def sorStep (A : Matrix ι ι 𝕜) (ω : ℝ) (b x : ι → 𝕜) : ι → 𝕜 :=
  splittingStep (A.sorPreconditioner ω) (A.sorPreconditioner ω - A) b x

/-- At relaxation parameter `1`, the SOR step is the Gauss–Seidel step. -/
lemma sorStep_one (A : Matrix ι ι 𝕜) (b x : ι → 𝕜) :
    A.sorStep 1 b x = A.gaussSeidelStep b x := by
  simp only [sorStep, gaussSeidelStep, sorPreconditioner, gaussSeidelPreconditioner,
    map_one, div_one]

end Ordered

end Matrix

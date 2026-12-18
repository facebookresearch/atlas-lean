/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.SimultaneousDiagonalization
public import Mathlib.Analysis.Matrix.Hermitian

@[expose] public section

namespace MathlibExtTest.Analysis.InnerProductSpace.SimultaneousDiagonalization

open MathlibExt.Analysis.InnerProductSpace.SimultaneousDiagonalization Matrix

/-!
# Tests for the simultaneous diagonalization theorem

On the plane `EuclideanSpace ℝ (Fin 2)`: the coordinate swap and `2 I` plus the swap are
symmetric and commute, though neither is diagonal in the standard basis, so the theorem gives
them an orthonormal basis of common eigenvectors, on which the swap acts by `1` or `-1`. The
swap and the projection onto the first coordinate are symmetric but do not commute, so no
orthonormal basis consists of common eigenvectors of them. The last two checks show that the
hypotheses matter: in an infinite-dimensional space no orthonormal basis is indexed by
`Fin (Module.finrank 𝕜 E)`, though `0` commutes with `0`, and the nilpotent shift `(x, y) ↦ (y, 0)`
of the plane commutes with itself, but no orthonormal basis consists of its eigenvectors.
-/

noncomputable section Plane

/-- The operator of a real `2 × 2` matrix on the plane. -/
private abbrev op (M : Matrix (Fin 2) (Fin 2) ℝ) : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) :=
  toEuclideanLin M

private theorem op_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) : op (M * N) = op M * op N :=
  toLpLin_mul_same 2 M N

/-- Matrices that commute give operators that commute. -/
private theorem commute_op {M N : Matrix (Fin 2) (Fin 2) ℝ} (h : M * N = N * M) :
    Commute (op M) (op N) := by
  change op M * op N = op N * op M
  rw [← op_mul, ← op_mul, h]

/-- The coordinate swap `(x, y) ↦ (y, x)`. -/
private def swapM : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- `2 I` plus the swap, `(x, y) ↦ (2 x + y, x + 2 y)`. -/
private def twoAddSwapM : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- The projection `(x, y) ↦ (x, 0)` onto the first coordinate. -/
private def projM : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The nilpotent shift `(x, y) ↦ (y, 0)`. -/
private def shiftM : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private theorem isSymmetric_swap : (op swapM).IsSymmetric := by
  refine isSymmetric_toEuclideanLin_iff.mpr ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapM]

private theorem isSymmetric_twoAddSwap : (op twoAddSwapM).IsSymmetric := by
  refine isSymmetric_toEuclideanLin_iff.mpr ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoAddSwapM]

private theorem isSymmetric_proj : (op projM).IsSymmetric := by
  refine isSymmetric_toEuclideanLin_iff.mpr ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projM]

private theorem commute_swap_twoAddSwap : Commute (op swapM) (op twoAddSwapM) := by
  refine commute_op ?_
  simp only [swapM, twoAddSwapM, mul_fin_two]
  norm_num

/-- The swap is an involution. -/
private theorem swap_mul_swap : op swapM * op swapM = 1 := by
  rw [← op_mul, show swapM * swapM = 1 by
    simp only [swapM, mul_fin_two, one_fin_two]
    norm_num]
  exact toLpLin_one (R := ℝ) (n := Fin 2) 2

/-- The swap and `2 I` plus the swap are diagonal in a common orthonormal basis, on which the swap
acts by `1` or `-1`. -/
example : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)),
    (∀ i, op swapM (b i) = b i ∨ op swapM (b i) = -b i) ∧
      ∀ i, ∃ ν : ℝ, op twoAddSwapM (b i) = ν • b i := by
  obtain ⟨b, hA, hB⟩ :=
    (commute_iff_exists_orthonormalBasis_forall_apply_eq_smul isSymmetric_swap
      isSymmetric_twoAddSwap).mp commute_swap_twoAddSwap
  refine ⟨b, fun i => ?_, hB⟩
  obtain ⟨μ, hμ⟩ := hA i
  -- Applying the swap twice gives `μ * μ = 1`, as `b i ≠ 0`.
  have h2 : (μ * μ) • b i = b i := by
    have := congrArg (fun T : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) => T (b i)) swap_mul_swap
    simp only [mul_apply_eq_comp, hμ, map_smul, smul_smul] at this
    exact this
  have hμμ : μ * μ = 1 := by
    by_contra hne
    have h0 : (μ * μ - 1) • b i = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    exact b.orthonormal.ne_zero i (by simpa [sub_ne_zero.mpr hne] using h0)
  rcases mul_self_eq_one_iff.mp hμμ with rfl | rfl
  · exact Or.inl (by rw [hμ, one_smul])
  · exact Or.inr (by rw [hμ, neg_one_smul])

/-- The swap and the projection onto the first coordinate do not commute: on `(0, 1)` the swap
then the projection gives `(1, 0)`, the projection then the swap gives `0`. -/
private theorem not_commute_swap_proj : ¬Commute (op swapM) (op projM) := by
  intro h
  have := congrArg (fun T : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) =>
    (T (EuclideanSpace.single 1 1)) 0) h.eq
  simp [mul_apply_eq_comp, toLpLin_apply, swapM, projM] at this

/-- So no orthonormal basis consists of common eigenvectors of the swap and the projection. -/
example : ¬∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)),
    (∀ i, ∃ μ : ℝ, op swapM (b i) = μ • b i) ∧ ∀ i, ∃ ν : ℝ, op projM (b i) = ν • b i :=
  mt (commute_iff_exists_orthonormalBasis_forall_apply_eq_smul isSymmetric_swap
    isSymmetric_proj).mpr not_commute_swap_proj

/-- Symmetry is needed: the nilpotent shift commutes with itself, but no orthonormal basis
consists of its eigenvectors. An eigenvalue `μ` of a basis vector has `μ * μ = 0`, as the shift
squares to `0`, so the shift would vanish on the basis. -/
example : Commute (op shiftM) (op shiftM) ∧
    ¬∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)),
      (∀ i, ∃ μ : ℝ, op shiftM (b i) = μ • b i) ∧ ∀ i, ∃ ν : ℝ, op shiftM (b i) = ν • b i := by
  refine ⟨Commute.refl _, fun ⟨b, hA, _⟩ => ?_⟩
  have hsq : op shiftM * op shiftM = 0 := by
    rw [← op_mul, show shiftM * shiftM = 0 by
      simp only [shiftM, mul_fin_two]
      norm_num
      exact (eta_fin_two 0).symm]
    exact map_zero _
  have hzero : op shiftM = 0 := by
    refine b.toBasis.ext fun i => ?_
    obtain ⟨μ, hμ⟩ := hA i
    rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply, hμ]
    have h2 : (μ * μ) • b i = 0 := by
      have := congrArg (fun T : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) => T (b i)) hsq
      simp only [mul_apply_eq_comp, hμ, map_smul, smul_smul, LinearMap.zero_apply] at this
      exact this
    have hμ0 : μ = 0 := by
      rcases smul_eq_zero.mp h2 with h | h
      · exact mul_self_eq_zero.mp h
      · exact absurd h (b.orthonormal.ne_zero i)
    rw [hμ0, zero_smul]
  have := congrArg (fun T : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) =>
    (T (EuclideanSpace.single 1 1)) 0) hzero
  simp [toLpLin_apply, shiftM] at this

end Plane

/-- Finite dimension is needed: in an infinite-dimensional space no orthonormal basis is indexed
by `Fin (Module.finrank 𝕜 E)`, as a finite basis would make the space finite-dimensional, so
the right side fails even for `A = B = 0`, which commute. -/
example {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (hE : ¬FiniteDimensional 𝕜 E) (A B : E →ₗ[𝕜] E) :
    ¬∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      (∀ i, ∃ μ : 𝕜, A (b i) = μ • b i) ∧ ∀ i, ∃ ν : 𝕜, B (b i) = ν • b i :=
  fun ⟨b, _⟩ => hE (Module.Finite.of_basis b.toBasis)

#print axioms commute_iff_exists_orthonormalBasis_forall_apply_eq_smul

end MathlibExtTest.Analysis.InnerProductSpace.SimultaneousDiagonalization

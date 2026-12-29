/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.MetzlerWeakPerron

/-!
# Nonnegative Perron eigenvectors

The Metzler spectral bound supplies a nonnegative eigenvector. To identify its eigenvalue with
the spectral radius, we compare the coordinatewise moduli of complex eigenvectors using the
nonnegative inverse of a shifted matrix.

## References

* [Y. Saad, *Iterative Methods for Sparse Linear Systems* (2nd ed., §1.10, remark after
  Theorem 1.25 and proof of Theorem 1.29)][saad2003iterative]
-/

namespace WantedExt.Analysis.PerronEigenvectorWanted

open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted
open scoped Matrix

-- Above the spectral bound, the shift is a nonsingular M-matrix.
private theorem isNonsingularMMatrix_shift {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {t : ℝ}
    (ht : ∀ z ∈ spectrum ℂ (toComplexMatrix B), z.re < t) :
    (t • (1 : Matrix n n ℝ) - B).IsNonsingularMMatrix := by
  refine ⟨fun i j hij => by simp [Matrix.one_apply_ne hij, hB i j], ?_⟩
  intro z hz
  rw [neg_sub, Matrix.map_sub _ (map_sub _), Matrix.map_smul_one_algebraMap,
    ← spectrum.sub_singleton_eq] at hz
  obtain ⟨w, hw, _, rfl, rfl⟩ := hz
  exact sub_neg.mpr (ht w hw)

-- For a complex eigenvector x at z, the triangle inequality gives (‖z‖I - B)|x| ≤ 0.
-- If ‖z‖ exceeded the spectral bound, applying the nonnegative inverse would give |x| ≤ 0.
private theorem norm_le_of_re_le {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {r : ℝ}
    (hr : ∀ w ∈ spectrum ℂ (toComplexMatrix B), w.re ≤ r)
    {z : ℂ} (hz : z ∈ spectrum ℂ (toComplexMatrix B)) : ‖z‖ ≤ r := by
  by_contra! hlt
  let M := ‖z‖ • (1 : Matrix n n ℝ) - B
  have hM : M.IsNonsingularMMatrix :=
    isNonsingularMMatrix_shift hB fun w hw => (hr w hw).trans_lt hlt
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨x, hx, hx₀⟩ := hz.exists_hasEigenvector
  have heig : (toComplexMatrix B) *ᵥ x = z • x := Module.End.mem_eigenspace_iff.mp hx
  let y := fun i => ‖x i‖
  have hMy : M *ᵥ y ≤ 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_nonpos]
    intro i
    calc
      ‖z‖ * ‖x i‖ = ‖((toComplexMatrix B) *ᵥ x) i‖ := by simp [heig]
      _ ≤ ∑ j, ‖(toComplexMatrix B) i j * x j‖ := norm_sum_le _ _
      _ = (B *ᵥ y) i := by
        simp [Matrix.mulVec, dotProduct, toComplexMatrix, y, Real.norm_of_nonneg (hB i _)]
  have hy : M⁻¹ *ᵥ (M *ᵥ y) ≤ 0 := fun i =>
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hM.inv_nonneg i j) (hMy j)
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hy
  exact hx₀ (funext fun i => norm_le_zero_iff.mp (hy i))

public section

-- Keep the decidable-equality binder of the wanted statement.
set_option linter.unusedDecidableInType false in
/-- **Perron eigenvector of a nonnegative matrix.** Let $B$ be a real square matrix with rows and
columns indexed by a nonempty finite set, with nonnegative entries (not necessarily irreducible).
Then the spectral radius of $B$ is an eigenvalue of $B$: there is a vector $u \ne 0$ with
nonnegative entries such that $B u = \rho(B) u$, where $\rho(B)$ is
`(spectralRadius ℂ (toComplexMatrix B)).toReal`, the spectral radius of the complexification of $B$,
expressed as a real number.

This is the weak form of the Perron–Frobenius theorem.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.10,
Theorem 1.25 and the relaxed version for reducible matrices stated after it, as used in the proof
of Theorem 1.29. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
-/
theorem perron_eigenvector_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (B : Matrix n n ℝ) (hB : ∀ i j, 0 ≤ B i j) :
    ∃ u : n → ℝ, u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧
      B.mulVec u = (spectralRadius ℂ (toComplexMatrix B)).toReal • u := by
  obtain ⟨r, u, hu, hsum, hBu, hre⟩ :=
    MetaMathlibExt.Matrix.exists_nonneg_eigenvector_of_metzler fun i j _ => hB i j
  have hu₀ : u ≠ 0 := fun h => by simp [h] at hsum
  have hr : (r : ℂ) ∈ spectrum ℂ (toComplexMatrix B) :=
    MetaMathlibExt.Matrix.mem_spectrum_of_mulVec_eq_smul hu₀ hBu
  have hnorm := fun z hz => norm_le_of_re_le hB hre (z := z) hz
  have hr₀ := (norm_nonneg (r : ℂ)).trans (hnorm r hr)
  have hρ : spectralRadius ℂ (toComplexMatrix B) = ENNReal.ofReal r := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm
    · refine iSup₂_le fun z hz => ?_
      simpa only [ofReal_norm, eNorm_eq_nnNorm] using ENNReal.ofReal_le_ofReal (hnorm z hz)
    · apply le_iSup₂_of_le (r : ℂ) hr
      change ENNReal.ofReal r ≤ ‖(r : ℂ)‖ₑ
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr₀]
  exact ⟨u, hu₀, hu, by rwa [hρ, ENNReal.toReal_ofReal hr₀]⟩

end

end WantedExt.Analysis.PerronEigenvectorWanted

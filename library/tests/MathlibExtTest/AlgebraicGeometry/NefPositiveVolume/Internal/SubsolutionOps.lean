/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SubsolutionOps

/-!
# Forms of type (1,1), smooth maxima and subsolutions

Values of the definitions on complex Euclidean space, and the existence of subsolutions at `lam = 1`
on a compact complex manifold with a positive (1,1)-form and a top form of positive density.
-/

namespace MathlibExtTest.AlgebraicGeometry.NefPositiveVolume.Internal.SubsolutionOps

open MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
open MathlibExt.AlgebraicGeometry
open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open scoped Manifold ContDiff

variable {n : ℕ}

-- The determinant and the trace of multiples of the standard form.
example (c : ℝ) : formDet (c • stdForm n) = c ^ n := by
  rw [formDet_const_smul, formDet_stdForm, mul_one]

example : formTrace (stdForm n) (stdForm n) = n := formTrace_self stdForm_pos

-- The negative of the standard form is not nonnegative in positive dimension.
example : ¬ Psd ((-1 : ℝ) • stdForm 1) := fun h ↦ by
  have h1 := h.2 (stdVec 0)
  rw [ContinuousAlternatingMap.smul_apply, stdForm_quad] at h1
  norm_num [stdVec] at h1

-- The zero form is nonnegative but not positive in positive dimension.
example : Psd (0 : TwoForm n) := ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl⟩

example : ¬ Pos (0 : TwoForm 1) := fun h ↦
  lt_irrefl _ (h.2 (stdVec 0) (by simp [stdVec]))

-- The complex matrix of `d dᶜ h` is four times the transpose of the complex Hessian of `h`.
example {h : Coordinates n → ℝ} {z : Coordinates n} (hh : ContDiffAt ℝ 2 h z) :
    formMat (ddcEuclid h z) = (4 : ℂ) • (MetaMathlibExt.complexHessian h z).transpose := by
  ext j k
  have hs := hh.isSymmSndFDerivAt (by simp)
  rw [Matrix.smul_apply, Matrix.transpose_apply, MetaMathlibExt.complexHessian_apply, smul_eq_mul,
    formMat, sesq, ddcEuclid_apply hh, ddcEuclid_apply hh, I_smul_I]
  simp only [MetaMathlibExt.realHessian]
  rw [hs.eq (stdVec k) (stdVec j), hs.eq (Complex.I • stdVec k) (Complex.I • stdVec j),
    hs.eq (Complex.I • stdVec k) (stdVec j), map_neg, hs.eq (stdVec k) (Complex.I • stdVec j)]
  apply Complex.ext
  · simp; ring
  · simp; ring

-- The wedge product of two functions of one vector is the antisymmetrised product.
example {E : Type*} (a b : (Fin 1 → E) → ℝ) (v : Fin (1 + 1) → E) :
    wedgeVal 1 1 a b v =
      a (fun _ ↦ v 0) * b (fun _ ↦ v 1) - a (fun _ ↦ v 1) * b (fun _ ↦ v 0) := by
  have h1 (i : Fin 1) : Fin.castAdd 1 i = 0 := by rw [Subsingleton.elim i 0]; rfl
  have h2 (i : Fin 1) : Fin.natAdd 1 i = 1 := by rw [Subsingleton.elim i 0]; rfl
  rw [wedgeVal, show (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))) = {1, Equiv.swap 0 1} from by
    decide, Finset.sum_pair (by decide)]
  simp only [h1, h2]
  simp [sub_eq_add_neg]

-- The average of a constant function against a mollifier is the constant.
example {r : ℝ} (hr : 0 < r) (c : ℝ) (x : Coordinates n) :
    mollify (mollifier n r hr) (fun _ ↦ c) x = c := by
  rw [mollify, MeasureTheory.integral_mul_const, mollifier_integral, one_mul]

-- The smooth maximum is the maximum away from the diagonal.
example : smoothMax 1 0 2 = 2 := smoothMax_eq_right one_pos (by norm_num)

example (a b : ℝ) : max a b - 1 ≤ smoothMax 1 a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith [le_smoothMax_right (a := a) (b := b) one_pos]
  · rw [max_eq_left h]; exact le_smoothMax_left one_pos

-- The set of the Monge-Ampère inequality contains the standard form with the number zero.
example : ((stdForm n, 0) : TwoForm n × ℝ) ∈ mongeAmpereSet n :=
  ⟨stdForm_pos.psd, by simp [formDet_stdForm]⟩

-- On a compact manifold with a positive form and a positive top form there are subsolutions.
example {M : Type} [TopologicalSpace M] [CompactSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    [ExteriorTheory ℝ (Coordinates n) M] (R : RealCoordinateMap n) (χ : Forms n M 2)
    (hχ : ∀ x, Pos (formAt χ.val x)) (μ : Forms n M (n * 2))
    (hμ : ∀ x, 0 < topDensity rfl μ x) : ∃ v, IsSubsolution χ rfl μ 1 v := by
  obtain ⟨C, -, hC⟩ := exists_isSubsolution_const R χ hχ rfl μ hμ one_pos
  exact ⟨_, hC⟩

end MathlibExtTest.AlgebraicGeometry.NefPositiveVolume.Internal.SubsolutionOps

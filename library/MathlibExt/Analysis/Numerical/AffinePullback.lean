/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.WeakRepresentation
public import MathlibExt.Analysis.Distribution.Scaling
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Pulling representatives of weak derivatives back by an affine map

Transport restricted volume by the full affine homeomorphism and account for its Jacobian
before taking the infimum over representatives. This also works at exponent infinity.
-/

@[expose] public section

namespace MathlibExt.Analysis.ShapeRegularAffineScalingWanted

open MeasureTheory
open TestFunction (affineHomeomorph)
open scoped ENNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

variable {d : ℕ} {U V : Set (E d)} {p : ℝ≥0∞} {e : E d ≃L[ℝ] E d} {b : E d}

noncomputable section

/-- The factor by which the affine map scales the pushforward of volume. -/
def volumeFactor (e : E d ≃L[ℝ] E d) : ℝ≥0∞ :=
  (ENNReal.ofReal |LinearMap.det e.toLinearEquiv.toLinearMap|)⁻¹

lemma det_abs_pos (e : E d ≃L[ℝ] E d) :
    0 < |LinearMap.det e.toLinearEquiv.toLinearMap| := by
  rw [← LinearEquiv.coe_det]
  exact abs_pos.mpr (LinearEquiv.det e.toLinearEquiv).ne_zero

lemma volumeFactor_ne_zero (e : E d ≃L[ℝ] E d) : volumeFactor e ≠ 0 :=
  ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top

lemma volumeFactor_ne_top (e : E d ≃L[ℝ] E d) : volumeFactor e ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (det_abs_pos e)).ne'

lemma volumeFactor_symm (e : E d ≃L[ℝ] E d) :
    volumeFactor e.symm = ENNReal.ofReal |LinearMap.det e.toLinearEquiv.toLinearMap| := by
  change (ENNReal.ofReal |LinearMap.det e.toLinearEquiv.symm.toLinearMap|)⁻¹ = _
  rw [LinearEquiv.det_coe_symm, abs_inv, ENNReal.ofReal_inv_of_pos (det_abs_pos e), inv_inv]

private lemma map_volume_affine (e : E d ≃L[ℝ] E d) (b : E d) :
    Measure.map (affineHomeomorph e b) volume = volumeFactor e • volume := by
  have he : Measurable (e.toLinearEquiv.toLinearMap : E d → E d) := e.continuous.measurable
  have ht : Measurable (fun x : E d => x + b) := (continuous_id.add continuous_const).measurable
  change Measure.map ((fun x => x + b) ∘ e.toLinearEquiv.toLinearMap) volume = _
  rw [← Measure.map_map ht he,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (abs_pos.mp (det_abs_pos e)),
    abs_inv, ENNReal.ofReal_inv_of_pos (det_abs_pos e), Measure.map_smul _ ht.aemeasurable,
    map_add_right_eq_self]
  rfl

lemma map_restrict_affine (hV : IsCompact V) (h : Set.BijOn (affineHomeomorph e b) U V) :
    Measure.map (affineHomeomorph e b) (volume.restrict U) =
      volumeFactor e • volume.restrict V := by
  have heq : (affineHomeomorph e b) ⁻¹' V = U := by
    rw [← h.image_eq, Set.preimage_image_eq U (affineHomeomorph e b).injective]
  rw [← Measure.restrict_smul, ← map_volume_affine e b,
    Measure.restrict_map (affineHomeomorph e b).continuous.measurable hV.measurableSet, heq]

lemma integral_affine (hV : IsCompact V) (h : Set.BijOn (affineHomeomorph e b) U V)
    (g : E d → ℝ) :
    ∫ x in U, g (affineHomeomorph e b x) = (volumeFactor e).toReal * ∫ y in V, g y := by
  rw [← (affineHomeomorph e b).measurableEmbedding.integral_map g, map_restrict_affine hV h,
    integral_smul_measure, smul_eq_mul]

lemma eLpNorm_affine (hV : IsCompact V) (h : Set.BijOn (affineHomeomorph e b) U V)
    {g : E d → ℝ} (hg : MemLp g p (volume.restrict V)) :
    eLpNorm (g ∘ affineHomeomorph e b) p (volume.restrict U) =
      volumeFactor e ^ p.toReal⁻¹ * eLpNorm g p (volume.restrict V) := by
  have hm : AEStronglyMeasurable g (Measure.map (affineHomeomorph e b) (volume.restrict U)) := by
    rw [map_restrict_affine hV h]
    exact hg.aestronglyMeasurable.smul_measure _
  rw [← eLpNorm_map_measure hm (affineHomeomorph e b).continuous.measurable.aemeasurable,
    map_restrict_affine hV h, eLpNorm_smul_measure_of_ne_zero (volumeFactor_ne_zero e),
    one_div, ENNReal.toReal_inv, smul_eq_mul]

lemma memLp_affine (hV : IsCompact V) (h : Set.BijOn (affineHomeomorph e b) U V)
    {g : E d → ℝ} (hg : MemLp g p (volume.restrict V)) :
    MemLp (g ∘ affineHomeomorph e b) p (volume.restrict U) := by
  rw [memLp_iff, eLpNorm_affine hV h hg]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (volumeFactor_ne_top e)) hg.eLpNorm_lt_top

lemma contDiff_affine_symm (e : E d ≃L[ℝ] E d) (b : E d) :
    ContDiff ℝ ∞ (affineHomeomorph e b).symm := by
  change ContDiff ℝ ∞ (e.symm ∘ (fun y => y - b))
  exact e.symm.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma test_affine_symm (h : Set.BijOn (affineHomeomorph e b) U V)
    {ψ : E d → ℝ} (hψ : IsTestFunctionOn U ψ) :
    IsTestFunctionOn V (ψ ∘ (affineHomeomorph e b).symm) := by
  refine ⟨hψ.1.comp (contDiff_affine_symm e b), hψ.2.1.comp_homeomorph _, ?_⟩
  intro y hy
  have hx := hψ.2.2 (tsupport_comp_subset_preimage ψ (affineHomeomorph e b).symm.continuous hy)
  simpa using h.mapsTo hx

/-- A test action transported with the Jacobian inherits the exact volume factor. -/
lemma representationNorm_affine (hV : IsCompact V) (h : Set.BijOn (affineHomeomorph e b) U V)
    {k : ℕ} {A L : (E d → ℝ) → ℝ}
    (heq : ∀ ψ, IsTestFunctionOn U ψ →
      A ψ = (volumeFactor e).toReal * L (ψ ∘ (affineHomeomorph e b).symm)) :
    representationNorm U p k A ≤ volumeFactor e ^ p.toReal⁻¹ * representationNorm V p k L := by
  have h₀ : volumeFactor e ^ p.toReal⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (volumeFactor_ne_zero e))
      (by positivity : 0 ≤ p.toReal⁻¹)).ne'
  have htop : volumeFactor e ^ p.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (volumeFactor_ne_top e)
  unfold representationNorm
  simp only [ENNReal.mul_iInf_of_ne h₀ htop]
  refine le_iInf₂ fun g hg => iInf₂_le_of_le (g ∘ affineHomeomorph e b)
    ⟨memLp_affine hV h hg.1, ?_⟩ (eLpNorm_affine hV h hg.1).le
  intro ψ hψ
  rw [heq ψ hψ, hg.2 _ (test_affine_symm h hψ), mul_left_comm,
    ← integral_affine hV h (fun y => g y * (ψ ∘ (affineHomeomorph e b).symm) y)]
  simp

end

end MathlibExt.Analysis.ShapeRegularAffineScalingWanted

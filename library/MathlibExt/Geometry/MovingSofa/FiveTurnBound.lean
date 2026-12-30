/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MovingSofa
import MathlibExt.Geometry.MovingSofa.FiveTurnBound.MotionAngles
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# An upper bound of 2.37 for the moving sofa constant

Express each point in its entrance coordinates. The relative rotation
starts at one and may turn in either direction. Unless one position already
gives a narrow strip at each height, the motion reaches five rational
rotations. At those turns, compare the integrals of the upper and lower
envelopes of the corridor constraints. The six gaps use 64 rational dual
certificates checked by kernel reduction, one for each support of the
chosen first lengths.
-/

open scoped ENNReal

namespace MovingSofaWanted

/-- **Kallus–Romik upper bound for the moving sofa constant.** The moving sofa constant, the
supremum of the areas of connected Lebesgue-measurable planar shapes that a continuous rigid motion
can carry through the right-angled corridor of width $1$, is at most $2.37$.

Source: catalogue line 14, Kallus-Romik (2018). Numerical certificate not retained. -/
public theorem kallus_romik_upper :
    MovingSofa.optimalArea ≤ ENNReal.ofReal ((237 : ℝ) / 100) := by
  refine iSup_le fun K => iSup_le fun hK => ?_
  obtain ⟨_, hconn, m, hstart, hend, hpass⟩ := hK
  let F := fun z => Complex.measurableEquivRealProd (m.position 0 z)
  have hF : MeasureTheory.MeasurePreserving F :=
    Complex.volume_preserving_equiv_real_prod.comp
      ((MeasureTheory.measurePreserving_add_right MeasureTheory.volume (m.translation 0)).comp
        (rotation (m.rotation 0)).measurePreserving)
  have hcont : Continuous F := Complex.equivRealProdCLM.continuous.comp
    ((continuous_const.mul continuous_id).add continuous_const)
  let q := fun t => m.rotation t * (m.rotation 0)⁻¹
  let d := fun t => m.translation t - (q t : ℂ) * m.translation 0
  have hq : Continuous fun t => (q t : ℂ) :=
    (m.rotation.continuous.mul continuous_const).subtype_val
  have hq₀ : q 0 = 1 := mul_inv_cancel _
  have he (t : unitInterval) (z : ℂ) :
      (q t : ℂ).re * (F z).1 - (q t : ℂ).im * (F z).2 + (d t).re = (m.position t z).re ∧
      (q t : ℂ).im * (F z).1 + (q t : ℂ).re * (F z).2 + (d t).im = (m.position t z).im := by
    have h : m.position t z = (q t : ℂ) * m.position 0 z + d t := by
      dsimp only [MovingSofa.Motion.position, d, q]
      rw [mul_add, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel_right, add_assoc,
        add_sub_cancel]
    rw [h, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, add_comm
      ((q t : ℂ).re * (m.position 0 z).im)]
    exact ⟨rfl, rfl⟩
  refine (MeasureTheory.measure_mono (Set.subset_preimage_image F K)).trans
    ((hF.measure_preimage_le _).trans ?_)
  refine MovingSofa.FiveTurnBound.volume_le_of_rotations (F '' K)
    (hconn.image F hcont.continuousOn) ?_ (fun t => (q t : ℂ).re) (fun t => (q t : ℂ).im)
    (fun t => (d t).re) (fun t => (d t).im)
    (Complex.continuous_re.comp hq) (Complex.continuous_im.comp hq)
    ?_ (by simp [hq₀]) (by simp [hq₀]) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (hstart ⟨z, hz, rfl⟩).2
  · intro t
    simpa only [Complex.normSq_apply, sq] using Circle.normSq_coe (q t)
  · rintro t _ ⟨z, hz, rfl⟩
    rw [(he t z).1, (he t z).2]
    rcases hpass t ⟨z, hz, rfl⟩ with h | h
    · exact ⟨h.1, h.2.1, Or.inr h.2.2⟩
    · exact ⟨h.2.1, h.2.2, Or.inl h.1⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [(he 1 z).1]
    have h := hend ⟨z, hz, rfl⟩
    exact ⟨h.1, h.2.1⟩

end MovingSofaWanted

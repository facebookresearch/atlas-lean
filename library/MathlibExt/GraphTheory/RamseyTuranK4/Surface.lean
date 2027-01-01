/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.GraphTheory.RamseyTuranK4.RadialSector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Surface measure and sets of small diameter

Surface area is proportional to the volume of the open radial sector under a set on the sphere.
-/

open MeasureTheory Metric Set
open scoped Pointwise ENNReal

namespace MathlibExt.GraphTheory.RamseyTuranK4

/-- **Diameter bound for relative surface area.** Let $a\le1$. A measurable set of unit
vectors in dimension $h$ whose pairwise distances are at most $2-a$ has area at most
$\exp(-ah/2)$ times the area of the whole sphere. -/
public theorem area_le_of_diameter {h : ℕ} {s : Set (sphere (0 : EuclideanSpace ℝ (Fin h)) 1)}
    (hs : MeasurableSet s) {a : ℝ} (ha₁ : a ≤ 1) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 - a) :
    (volume : Measure (EuclideanSpace ℝ (Fin h))).toSphere.real s ≤
      Real.exp (-a * h / 2) * (volume : Measure (EuclideanSpace ℝ (Fin h))).toSphere.real univ := by
  let A := Subtype.val '' s
  have hA : A ⊆ closedBall (0 : EuclideanSpace ℝ (Fin h)) 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property.le
  have hpair : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 2 - a := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hd x hx y hy
  have hsec := (measure_mono (μ := volume) (Set.smul_subset_smul
    (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) (Subset.rfl (s := A)))).trans
      (volume_radialSector_le hA (by linarith) hpair)
  have hr : 0 ≤ (2 - a) / 2 := by linarith
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne hsec
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)] at hreal
  have he : ((2 - a) / 2) ^ h ≤ Real.exp (-a * h / 2) := by
    calc
      _ ≤ (Real.exp (-a / 2)) ^ h :=
        pow_le_pow_left₀ hr (by linarith [Real.add_one_le_exp (-a / 2)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Measure.toSphere_real_apply_univ, measureReal_def, Measure.toSphere_apply' _ hs,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, finrank_euclideanSpace_fin]
  change (h : ℝ) * volume.real (Ioo (0 : ℝ) 1 • A) ≤ _
  change volume.real (Ioo (0 : ℝ) 1 • A) ≤ _ * volume.real _ at hreal
  calc _ ≤ (h : ℝ) * (Real.exp (-a * h / 2) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin h)) 1)) :=
          mul_le_mul_of_nonneg_left (hreal.trans (mul_le_mul_of_nonneg_right he measureReal_nonneg))
            (Nat.cast_nonneg _)
       _ = _ := by ring

end MathlibExt.GraphTheory.RamseyTuranK4

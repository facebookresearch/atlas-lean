/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.LakeHypsography
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the hypsographic area of a lake

Two lakes in the plane, with Lebesgue measure as horizontal area:

* a flat bed, 2 m deep under a footprint of 1 m², whose hypsographic area at the exact depth of
  the bed is the whole footprint, not zero;
* a terraced basin with a footprint of 300 m², 2 m deep except over an inner terrace of 100 m²
  that is 4 m deep. Its area is 300 m² down to 2 m and 100 m² from just below 2 m down to 4 m, so
  the water layers 0–2 m and 2–4 m hold 600 m³ and 200 m³: the interface depth, where the area
  jumps, contributes no volume.
-/

open MeasureTheory Set Domains.EarthScience
open scoped ENNReal

/-! ### A flat bed -/

-- The unit-square footprint and a bed 2 m deep everywhere.
private def flatFootprint : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private def flatDepth : ℝ × ℝ → ℝ := fun _ => 2

private lemma volume_flatFootprint : volume flatFootprint = 1 := by
  rw [flatFootprint, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

-- At the exact depth of the flat bed, the area is the whole footprint, 1 m².
example : hypsographicArea volume flatFootprint flatDepth 2 = 1 := by
  rw [hypsographicArea_eq_measure_of_forall_le (d := flatDepth) (z := 2) fun _ _ => le_rfl,
    volume_flatFootprint]

example : hypsographicArea volume flatFootprint flatDepth 2 ≠ 0 := by
  rw [hypsographicArea_eq_measure_of_forall_le (d := flatDepth) (z := 2) fun _ _ => le_rfl,
    volume_flatFootprint]
  exact one_ne_zero

-- Below the flat bed, the area is zero.
example {z : ℝ} (hz : 2 < z) : hypsographicArea volume flatFootprint flatDepth z = 0 :=
  hypsographicArea_eq_zero_of_forall_lt fun _ _ => hz

-- At the surface, the area is the footprint's.
example : hypsographicArea volume flatFootprint flatDepth 0 = 1 := by
  rw [hypsographicArea_zero (d := flatDepth) fun _ _ => zero_le_two, volume_flatFootprint]

-- A footprint of finite area has a finite area at every depth.
example (z : ℝ) : hypsographicArea volume flatFootprint flatDepth z ≠ ∞ :=
  hypsographicArea_ne_top (by rw [volume_flatFootprint]; exact ENNReal.one_ne_top) flatDepth z

/-! ### A terraced basin -/

-- A footprint of 300 m², 4 m deep over its first 100 m² and 2 m deep elsewhere.
private def terraceFootprint : Set (ℝ × ℝ) := Icc 0 300 ×ˢ Icc 0 1

private noncomputable def terraceDepth (x : ℝ × ℝ) : ℝ := if x.1 ≤ 100 then 4 else 2

private lemma measurableSet_terraceFootprint : MeasurableSet terraceFootprint :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma measurable_terraceDepth : Measurable terraceDepth :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
    measurable_const

private lemma two_le_terraceDepth (x : ℝ × ℝ) : 2 ≤ terraceDepth x := by
  unfold terraceDepth
  split_ifs <;> norm_num

private lemma terraceDepth_le_four (x : ℝ × ℝ) : terraceDepth x ≤ 4 := by
  unfold terraceDepth
  split_ifs <;> norm_num

-- Down to 2 m, the area is the whole footprint, 300 m².
private lemma terrace_area_upper {z : ℝ} (hz : z ≤ 2) :
    hypsographicArea volume terraceFootprint terraceDepth z = 300 := by
  rw [hypsographicArea_eq_measure_of_forall_le fun x _ => hz.trans (two_le_terraceDepth x),
    terraceFootprint, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc]
  norm_num

-- Below 2 m and down to 4 m, the area is the inner terrace, 100 m².
private lemma terrace_area_lower {z : ℝ} (hz2 : 2 < z) (hz4 : z ≤ 4) :
    hypsographicArea volume terraceFootprint terraceDepth z = 100 := by
  have hset : terraceFootprint ∩ {x | z ≤ terraceDepth x} = Icc 0 100 ×ˢ Icc 0 1 := by
    ext ⟨u, v⟩
    simp only [terraceFootprint, terraceDepth, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨hu0, -⟩, hv⟩, hzd⟩
      split_ifs at hzd with hu
      · exact ⟨⟨hu0, hu⟩, hv⟩
      · linarith
    · rintro ⟨⟨hu0, hu⟩, hv⟩
      exact ⟨⟨⟨hu0, by linarith⟩, hv⟩, by simpa [hu] using hz4⟩
  rw [hypsographicArea, hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc]
  norm_num

-- At exactly 4 m, the bottom of the inner terrace still counts: the area is 100 m², not zero.
example : hypsographicArea volume terraceFootprint terraceDepth 4 = 100 :=
  terrace_area_lower (by norm_num) le_rfl

-- Below 4 m, the area is zero.
example {z : ℝ} (hz : 4 < z) : hypsographicArea volume terraceFootprint terraceDepth z = 0 :=
  hypsographicArea_eq_zero_of_forall_lt fun x _ => (terraceDepth_le_four x).trans_lt hz

-- Deeper means no more area: at 3 m the area is at most the area at 1 m.
example :
    hypsographicArea volume terraceFootprint terraceDepth 3 ≤
      hypsographicArea volume terraceFootprint terraceDepth 1 :=
  hypsographicArea_antitone volume terraceFootprint terraceDepth (by norm_num)

-- The upper layer, 0–2 m, holds 300 m² × 2 m = 600 m³.
example :
    (volume : Measure (ℝ × ℝ)).prod volume
        {p : (ℝ × ℝ) × ℝ | p.1 ∈ terraceFootprint ∧ 0 ≤ p.2 ∧ p.2 ≤ terraceDepth p.1 ∧
          p.2 ∈ Icc 0 2} = 600 := by
  rw [measure_prod_waterLayer_eq_setLIntegral_hypsographicArea volume
      measurableSet_terraceFootprint measurable_terraceDepth le_rfl,
    setLIntegral_congr_fun measurableSet_Icc fun z hz => terrace_area_upper hz.2,
    setLIntegral_const, Real.volume_Icc]
  norm_num

-- The lower layer, 2–4 m, holds 100 m² × 2 m = 200 m³: the area of 300 m² at the interface depth
-- 2 m adds nothing.
example :
    (volume : Measure (ℝ × ℝ)).prod volume
        {p : (ℝ × ℝ) × ℝ | p.1 ∈ terraceFootprint ∧ 0 ≤ p.2 ∧ p.2 ≤ terraceDepth p.1 ∧
          p.2 ∈ Icc 2 4} = 200 := by
  rw [measure_prod_waterLayer_eq_setLIntegral_hypsographicArea volume
      measurableSet_terraceFootprint measurable_terraceDepth zero_le_two,
    ← setLIntegral_congr Ioc_ae_eq_Icc,
    setLIntegral_congr_fun measurableSet_Ioc fun z hz => terrace_area_lower hz.1 hz.2,
    setLIntegral_const, Real.volume_Ioc]
  norm_num

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stem basal area from a diameter tape

This module defines `WantedExt.EarthScience.stem_basal_area`, the circular basal area of a
stem in square meters from its recorded over-bark diameter in centimeters, and proves
`WantedExt.EarthScience.stem_basal_area_spec`: for a stem with recorded over-bark diameter
`d > 0` in centimeters at breast height, the circular basal area in square meters is
`Real.pi * (d / 200) ^ 2`; the radius `d / 200` in meters is the radius `d / 2` in
centimeters divided by 100, and the area is `π r ^ 2` for that radius; for every positive
circumference `C` in centimeters the corresponding diameter is `C / π` with area
`(C / 200) ^ 2 / π`; and a second division of the diameter-tape reading by `π` scales the
area by `1 / π ^ 2`, hence gives a different value.

## Main results

- `WantedExt.EarthScience.stem_basal_area`: circular basal area in square meters from a
  recorded over-bark diameter in centimeters.
- `WantedExt.EarthScience.stem_basal_area_spec`: the diameter-tape spec described above.

Sources: University of Minnesota Duluth, Great Lakes Worm Watch, "Sampling Trees," for the
diameter scale, the half-diameter radius, the circle area and the metric conversion,
https://wormwatch.d.umn.edu/research/research-methods/sampling-trees; DuPlissis et al.,
_Woodland Stewardship_, 3rd ed., ch. 2, "Tree Diameter," for the ordinary-tape conversion
`d = C / π`, https://open.lib.umn.edu/woodlandstewardship/chapter/conducting-a-woodland-inventory/;
FAO, _National Forest Inventory Field Manual: Template_, §6.2.1 "Tree (Dbh) measurement," for
the over-bark measurement protocol, https://www.fao.org/4/ae578e/AE578E06.htm. The cited sources do
not prove the circumference-input area identity or the exact factor and disequality for a second
division by π; these are algebraic consequences of the circular-area definition.
-/

public section

namespace WantedExt.EarthScience

/-- Circular basal area of a stem, in square meters, from its recorded over-bark
diameter `d` in centimeters: `Real.pi * (d / 200) ^ 2`. The radius is `d / 2` centimeters, or
`d / 200` meters.

Source: University of Minnesota Duluth, Great Lakes Worm Watch, "Sampling Trees," "Basal Area"
(diameter scale, half-diameter radius, circle area and conversion to square meters),
https://wormwatch.d.umn.edu/research/research-methods/sampling-trees. -/
public noncomputable def stem_basal_area (d : ℝ) : ℝ :=
  -- The real `200` is written as a cast of the natural number `200`: a real numeral `200`
  -- elaborates through `instOfNatAtLeastTwo`, whose proof argument Lean abstracts into a private
  -- auxiliary lemma of this definition, and its name changes whenever the definition moves.
  Real.pi * (d / ((200 : ℕ) : ℝ)) ^ 2

/-- Circular basal area from a diameter tape: for a stem with recorded over-bark
diameter `d > 0` in centimeters at breast height, the circular basal area in square
meters is `stem_basal_area d = Real.pi * (d / 200) ^ 2`. The radius is `d / 2`
centimeters, hence `d / 200` meters, and the area is `π r ^ 2` for that radius.
A diameter tape reads `d` directly. For every positive circumference `C` in centimeters measured
with an ordinary tape, the corresponding diameter is `C / π` and
`stem_basal_area (C / π) = (C / 200) ^ 2 / π`. For the diameter-tape reading `d`, a second division
by `π` gives `stem_basal_area (d / π) = stem_basal_area d / π ^ 2` and
`stem_basal_area (d / π) ≠ stem_basal_area d`.

Sources: University of Minnesota Duluth, Great Lakes Worm Watch, "Sampling Trees," for the
diameter scale, the half-diameter radius, the circle area and the metric conversion,
https://wormwatch.d.umn.edu/research/research-methods/sampling-trees; DuPlissis et al.,
_Woodland Stewardship_, 3rd ed., ch. 2, "Tree Diameter," for the ordinary-tape conversion
`d = C / π`, https://open.lib.umn.edu/woodlandstewardship/chapter/conducting-a-woodland-inventory/;
FAO, _National Forest Inventory Field Manual: Template_, §6.2.1 "Tree (Dbh) measurement," for
the over-bark measurement protocol, https://www.fao.org/4/ae578e/AE578E06.htm. The cited sources do
not prove the circumference-input area identity or the exact factor and disequality for a second
division by π; these are algebraic consequences of the circular-area definition. -/
public theorem stem_basal_area_spec (d : ℝ) (hd : 0 < d) :
    let r_cm := d / 2
    let r_m := d / 200
    stem_basal_area d = Real.pi * (d / 200) ^ 2 ∧
    r_m = r_cm / 100 ∧
    stem_basal_area d = Real.pi * r_m ^ 2 ∧
    (∀ C : ℝ, 0 < C → stem_basal_area (C / Real.pi) = (C / 200) ^ 2 / Real.pi) ∧
    stem_basal_area (d / Real.pi) = stem_basal_area d / Real.pi ^ 2 ∧
    stem_basal_area (d / Real.pi) ≠ stem_basal_area d := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfactor : stem_basal_area (d / Real.pi) = stem_basal_area d / Real.pi ^ 2 := by
    unfold stem_basal_area
    field_simp
  refine ⟨rfl, by ring, rfl, ?_, hfactor, ?_⟩
  · intro C _
    unfold stem_basal_area
    field_simp
    ring
  · have hpos : 0 < stem_basal_area d := by
      unfold stem_basal_area
      have hd200 : 0 < d / 200 := by linarith
      have hsq : 0 < (d / 200) ^ 2 := by positivity
      exact mul_pos Real.pi_pos hsq
    have h1 : (1 : ℝ) < Real.pi ^ 2 := by
      nlinarith [Real.two_le_pi, Real.pi_pos]
    have hlt : stem_basal_area (d / Real.pi) < stem_basal_area d := by
      rw [hfactor]
      exact div_lt_self hpos h1
    exact ne_of_lt hlt

end WantedExt.EarthScience

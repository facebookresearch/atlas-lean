/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Category.TopCat.NeighborhoodDeformation

/-!
# Tests for neighborhood deformations

The origin of the real line has a neighborhood deformation, which passes to a space obtained by
attaching the line at its origin and to a disjoint union of lines. A map whose image is not closed
has no neighborhood deformation.
-/

open CategoryTheory Limits TopCat
open scoped unitInterval

namespace MathlibExtTest.NeighborhoodDeformation

/-- The inclusion of the origin in the real line. -/
def origin : TopCat.of PUnit.{1} ⟶ TopCat.of ℝ := TopCat.ofHom (.const _ 0)

/-- Scaling towards the origin. -/
noncomputable def scaling : TopCat.NeighborhoodDeformation origin where
  height := ⟨fun x : ℝ => |x|, by fun_prop⟩
  path := ContinuousMap.curry ⟨fun p : ℝ × I => (1 - p.2) * p.1, by fun_prop⟩
  height_eq_zero_iff x := abs_eq_zero.trans ⟨fun h => ⟨.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  path_zero x := by
    change (1 - ((0 : I) : ℝ)) * x = x
    simp
  path_base _ t := by
    change (1 - (t : ℝ)) * 0 = 0
    simp
  height_path x t h := by
    change |(1 - (t : ℝ)) * x| < 1
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 t.2.2)]
    exact (mul_le_of_le_one_left (abs_nonneg x) (by linarith [t.2.1])).trans_lt h
  path_one x _ := ⟨.unit, by
    change (0 : ℝ) = (1 - ((1 : I) : ℝ)) * x
    simp⟩

example : scaling.nbhd = {x : ℝ | |x| < 1} := rfl

example : (2 : ℝ) ∉ scaling.nbhd := by
  change ¬ |(2 : ℝ)| < 1
  norm_num

/-- Attaching the line at its origin to a point of any space keeps the height on the line. -/
example {A Y : TopCat.{0}} {a : TopCat.of PUnit.{1} ⟶ A} {r : A ⟶ Y} {b : TopCat.of ℝ ⟶ Y}
    (sq : IsPushout a origin r b) : (scaling.pushout sq).height (b (-3 : ℝ)) = 3 := by
  rw [TopCat.NeighborhoodDeformation.height_pushout]
  change |(-3 : ℝ)| = 3
  norm_num

/-- The points attached along the origin have height zero and do not move. -/
example {A Y : TopCat.{0}} {a : TopCat.of PUnit.{1} ⟶ A} {r : A ⟶ Y} {b : TopCat.of ℝ ⟶ Y}
    (sq : IsPushout a origin r b) (x : A) (t : I) :
    (scaling.pushout sq).height (r x) = 0 ∧ (scaling.pushout sq).path (r x) t = r x :=
  ⟨(scaling.pushout sq).height_base x, (scaling.pushout sq).path_base x t⟩

/-- A disjoint union of lines deforms to the family of its origins. -/
noncomputable example (J : Type) :
    TopCat.NeighborhoodDeformation (Limits.Sigma.map fun _ : J => origin) :=
  .coproduct (fun _ => scaling) (coproductIsCoproduct _) (coproductIsCoproduct _) _
    fun j => Limits.Sigma.ι_map _ j

/-- The image of a map with a neighborhood deformation is closed. -/
theorem isClosed_range {K L : TopCat.{0}} {i : K ⟶ L} (c : TopCat.NeighborhoodDeformation i) :
    IsClosed (Set.range i) := by
  have : Set.range i = c.height ⁻¹' {0} := Set.ext fun x => (c.height_eq_zero_iff x).symm
  rw [this]
  exact isClosed_singleton.preimage c.height.continuous

/-- The inclusion of an open interval in the line has no neighborhood deformation. -/
example : IsEmpty (TopCat.NeighborhoodDeformation
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (Set.Ioo (0 : ℝ) 1) ⟶ TopCat.of ℝ)) := by
  refine ⟨fun c => ?_⟩
  have h : IsClosed (Set.Ioo (0 : ℝ) 1) := by
    rw [← Subtype.range_val (s := Set.Ioo (0 : ℝ) 1)]
    exact isClosed_range c
  have h₀ : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact Set.left_mem_Icc.2 zero_le_one
  rw [h.closure_eq] at h₀
  exact lt_irrefl _ h₀.1

end MathlibExtTest.NeighborhoodDeformation

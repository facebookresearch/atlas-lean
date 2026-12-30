/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.MinimalFactors
import Mathlib.Tactic.Group

/-!
# Matching junctures in based boundary words

At a common cyclic juncture the two prefix labels end with the same partial syllable word. A
trivial turn disjoint from the cut system gives equality of their based group elements, allowing
the conjugates to merge. Crossing a glued stem instead changes the based label by the holonomy
of the hole; identifying the two copies of the stem does not identify their based labels.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

variable {G : Type*} [Group G]

/-- Two occurrences of the same stem point have the same based label in the cut polygon exactly
when the enclosed relator power is trivial. The return traversal has gone around the hole. -/
public theorem stem_prefix_eq_iff (base stem part : G) {rel : G} :
    base * (stem * rel * stem⁻¹) * part = base * part ↔ rel = 1 := by
  constructor
  · intro h
    have hc : stem * rel * stem⁻¹ = 1 := by
      apply mul_left_cancel (a := base)
      simpa using mul_right_cancel (b := part)
        (show base * (stem * rel * stem⁻¹) * part = base * 1 * part by simpa using h)
    exact (MulAut.conj stem).injective (hc.trans (map_one _).symm)
  · rintro rfl
    simp

/-- Equal based labels at matching junctures of two relator boundaries give a strictly shorter
product of conjugate powers. `i` and `j` count complete circuits before the common prefix `p`;
they are signed, and no sign or size condition is needed for this algebraic cancellation. -/
public theorem shorter_of_equal_based_junctures (w base p : G) (i j : ℤ)
    (u m v : List (ConjugateFactor G)) (f h : ConjugateFactor G)
    (he : base * f.1 * w ^ i * p =
      base * factorValue w f * (m.map (factorValue w)).prod * h.1 * w ^ j * p) :
    ∃ ds : List (ConjugateFactor G), ds.length < (u ++ f :: m ++ h :: v).length ∧
      (ds.map (factorValue w)).prod = ((u ++ f :: m ++ h :: v).map (factorValue w)).prod := by
  let M := (m.map (factorValue w)).prod
  have hc : f.1 * w ^ i = factorValue w f * M * h.1 * w ^ j := by
    apply mul_left_cancel (a := base)
    apply mul_right_cancel (b := p)
    simpa only [M, mul_assoc] using he
  have transport : M * h.1 = f.1 * w ^ (-f.2.val + i - j) := by
    calc M * h.1 = (factorValue w f)⁻¹ * (f.1 * w ^ i) * (w ^ j)⁻¹ := by rw [hc]; group
      _ = _ := by simp [factorValue, zpow_add, zpow_sub, mul_assoc]
  apply shorter_of_matching_factors w u m v f h
  change f.1 * w * f.1⁻¹ = (M * h.1) * w * (M * h.1)⁻¹
  rw [transport]
  group

end MathlibExt.GroupTheory.WiegoldNormalRank

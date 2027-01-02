/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.ConeBlock

/-!
# Filling positive-degree cycles

First subtract a boundary with the same lower coordinates as the cycle.
What remains is an upper-cell chain and is still a cycle. Injectivity of
the preceding pivot block forces this upper-cell chain to vanish.
-/

public section

namespace ThompsonCubical

private theorem in_range_upIn {n : ℕ} (x : ConeChains (n + 1)) (h : lowOut (n + 1) x = 0) :
    x ∈ LinearMap.range (upIn n) := by
  let e : Upper n ↪ ConeCell (n + 1) := ⟨Subtype.val, Subtype.val_injective⟩
  have hr : x ∈ Set.range (Finsupp.embDomain e) := by
    apply (Finsupp.mem_range_embDomain_iff ..).mpr
    intro c hc
    rcases upper_or_pivot c with hu | ⟨v, rfl⟩
    · exact ⟨⟨c, hu⟩, rfl⟩
    · exact False.elim (Finsupp.mem_support_iff.mp hc (DFunLike.congr_fun h v))
  obtain ⟨y, hy⟩ := hr
  exact ⟨y, (Finsupp.embDomain_eq_mapDomain e y).symm.trans hy⟩

/-- Every cycle of positive degree in the integral inverse cone is a boundary in the cone. -/
theorem cone_exact {n : ℕ} (x : ConeChains (n + 1)) (hx : coneBoundary n x = 0) :
    ∃ y, coneBoundary (n + 1) y = x := by
  obtain ⟨a, ha⟩ := (coneBlock_bijective (n + 1)).surjective (lowOut (n + 1) x)
  let y := upIn (n + 1) a
  change lowOut (n + 1) (coneBoundary (n + 1) y) = lowOut (n + 1) x at ha
  obtain ⟨b, hb⟩ := in_range_upIn (x - coneBoundary (n + 1) y) (by rw [map_sub, ha, sub_self])
  have hzero : coneBoundary n (upIn n b) = 0 := by
    rw [hb, map_sub, hx, coneBoundary_squared, sub_zero]
  have hz : coneBlock n b = coneBlock n 0 := by
    rw [map_zero]
    change lowOut n (coneBoundary n (upIn n b)) = 0
    rw [hzero, map_zero]
  have eb := (coneBlock_bijective n).injective hz
  rw [eb, map_zero] at hb
  exact ⟨y, (sub_eq_zero.mp hb.symm).symm⟩

/-- Every positive-degree integral group-ring cycle of the flipped complex is a boundary. -/
theorem boundary_exact {n : ℕ} (x : Chains (n + 1)) (hx : boundary n x = 0) :
    ∃ y, boundary (n + 1) y = x := by
  apply fill_of_inverseCone _ x hx
  intro z hz hzero
  obtain ⟨c, rfl, _⟩ := exists_coneLift hz
  have hc : coneBoundary n c = 0 := includeCone_injective n (by
    rw [includeCone_boundary, hzero, map_zero])
  obtain ⟨b, hb⟩ := cone_exact c hc
  exact ⟨includeCone _ b, by rw [← includeCone_boundary, hb]⟩

end ThompsonCubical

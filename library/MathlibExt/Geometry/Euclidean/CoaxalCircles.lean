/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.RadicalAxis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TFAE

/-!
# Coaxal circles

For three circles of positive radius with pairwise distinct centers in the Euclidean plane,
coaxality is equivalent to affine dependence of the power functions. In this case the centers
are collinear.
-/

open scoped Affine InnerProductSpace

namespace EuclideanGeometry.Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s t u : Sphere E}

private theorem exists_smul_of_radicalAxis_eq (h : radicalAxis s t = radicalAxis s u) :
    ∃ r : ℝ, r • (t.center - s.center) = u.center - s.center := by
  have hd := AffineSubspace.direction_le h.le
  rw [direction_radicalAxis, direction_radicalAxis, Submodule.orthogonal_le_orthogonal_iff,
    Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton] at hd
  exact hd

private theorem power_sub_power_of_mem_radicalAxis (hst : s.center ≠ t.center)
    {p : E} (hp : p ∈ radicalAxis s t) (x : E) :
    s.power x - t.power x = 2 * ⟪x - p, t.center - s.center⟫_ℝ := by
  have h := power_sub_power_eq_two_inner s t hst p
  rw [(mem_radicalAxis_iff hst p).mp hp, sub_self, inner_sub_left] at h
  rw [power_sub_power_eq_two_inner s t hst, inner_sub_left, inner_sub_left]
  linear_combination -h

private theorem third_coeff_ne_zero (hst : s.center ≠ t.center) {a b c : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hsum : a + b + c = 0)
    (hp : ∀ x, a * s.power x + b * t.power x + c * u.power x = 0) : c ≠ 0 := by
  rintro rfl
  simp only [zero_mul, add_zero] at hsum hp
  have h (x : E) : a * (s.power x - t.power x) = 0 := by
    linear_combination hp x - t.power x * hsum
  specialize h (t.center - s.center + radicalAxisPoint s t)
  rw [power_sub_power_eq_two_inner s t hst, add_sub_cancel_right] at h
  have ha := (mul_eq_zero.mp h).resolve_right (mul_ne_zero two_ne_zero
    (real_inner_self_pos.mpr (sub_ne_zero.mpr hst.symm)).ne')
  have hb : b = 0 := by simpa [ha] using hsum
  simp [ha, hb] at hne

/-- **Coaxal circles criterion.** Let $s,t,u$ be circles in a real Euclidean plane with
pairwise distinct centers and positive radii. Write $L_{ij}$ for the locus of points of equal
power with respect to $i$ and $j$, where power is squared distance to the center minus squared
radius. The following are equivalent:

1. $L_{st}=L_{su}=L_{tu}$.
2. $L_{st}=L_{su}$.
3. Some real coefficients, not all zero and summing to zero, give a linear combination of the
   three power functions that vanishes at every point.

Under these conditions the centers are collinear. Radius positivity specifies genuine circles;
the identities for powers used here do not require it. -/
public theorem coaxal_circles_criterion [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (hst : s.center ≠ t.center) (hsu : s.center ≠ u.center) (htu : t.center ≠ u.center)
    (_hs : 0 < s.radius) (_ht : 0 < t.radius) (_hu : 0 < u.radius) :
    [radicalAxis s t = radicalAxis s u ∧ radicalAxis s u = radicalAxis t u,
     radicalAxis s t = radicalAxis s u,
     ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ a + b + c = 0 ∧
       ∀ x, a * s.power x + b * t.power x + c * u.power x = 0].TFAE ∧
    (radicalAxis s t = radicalAxis s u → Collinear ℝ ({s.center, t.center, u.center} : Set E)) := by
  have hpoint : radicalAxisPoint s t ∈ radicalAxis s t := by
    rw [radicalAxis_eq_mk']
    exact AffineSubspace.self_mem_mk' _ _
  constructor
  · tfae_have 1 → 2 := And.left
    tfae_have 2 → 3 := by
      intro h
      obtain ⟨r, hr⟩ := exists_smul_of_radicalAxis_eq h
      refine ⟨r - 1, -r, 1, Or.inr (Or.inr one_ne_zero), by ring, fun x ↦ ?_⟩
      have hu := power_sub_power_of_mem_radicalAxis hsu (p := radicalAxisPoint s t) (h ▸ hpoint) x
      rw [← hr, real_inner_smul_right] at hu
      linear_combination r * power_sub_power_eq_two_inner s t hst x - hu
    tfae_have 3 → 1 := by
      rintro ⟨a, b, c, hne, hsum, hp⟩
      have hc := third_coeff_ne_zero hst hne hsum hp
      have heq {x : E} (hx : x ∈ radicalAxis s t) : s.power x = u.power x := by
        specialize hp x
        rw [← (mem_radicalAxis_iff hst x).mp hx] at hp
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp ?_).resolve_left hc
        linear_combination s.power x * hsum - hp
      have eq_of_le {v w : Sphere E} (hvw : v.center ≠ w.center)
          (hle : radicalAxis s t ≤ radicalAxis v w) : radicalAxis s t = radicalAxis v w := by
        refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨_, hpoint⟩ hle
        apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
        rw [finrank_direction_radicalAxis hdim hst, finrank_direction_radicalAxis hdim hvw]
      have hsu' := eq_of_le hsu fun x hx ↦ (mem_radicalAxis_iff hsu x).mpr (heq hx)
      refine ⟨hsu', hsu'.symm.trans (eq_of_le htu fun x hx ↦ ?_)⟩
      rw [mem_radicalAxis_iff htu, ← heq hx]
      exact ((mem_radicalAxis_iff hst x).mp hx).symm
    tfae_finish
  · intro h
    rw [Set.pair_comm t.center u.center, Set.insert_comm]
    apply collinear_insert_of_mem_affineSpan_pair
    rw [← vsub_vadd u.center s.center, vadd_left_mem_affineSpan_pair]
    exact exists_smul_of_radicalAxis_eq h

end EuclideanGeometry.Sphere

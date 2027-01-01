/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.StarCollapse.Quotient
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-!
# The ordinary radial coordinates for a collapsed round ball
-/

public noncomputable section
open Set Metric NormedSpace
open scoped unitInterval
namespace Topology.StarCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a x : E} {r : ℝ}

lemma ball_distance (hr : 0 ≤ r) : infDist x (closedBall a r) = max (dist x a - r) 0 := by
  by_cases h : dist x a ≤ r
  · rw [infDist_zero_of_mem (show x ∈ closedBall a r from h), max_eq_right (sub_nonpos.mpr h)]
  · have hp : r < dist x a := lt_of_not_ge h
    rw [max_eq_left (sub_nonneg.mpr hp.le)]
    have hx : x ≠ a := dist_pos.mp (hr.trans_lt hp)
    let u := normalize (x - a)
    have hu : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr hx)
    have ray : x = a + dist x a • u := by simp [u, dist_eq_norm]
    have hy : a + r • u ∈ closedBall a r := by
      simp [mem_closedBall, dist_eq_norm, norm_smul, hu, abs_of_nonneg hr]
    refine le_antisymm ((infDist_le_dist_of_mem hy).trans_eq ?_) ?_
    · calc
        dist x (a + r • u) = dist (a + dist x a • u) (a + r • u) := congrArg (dist · _) ray
        _ = _ := by simp [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu,
                      abs_of_nonneg (sub_nonneg.mpr (dist_eq_norm x a ▸ hp.le))]
    · apply (le_infDist ⟨a, mem_closedBall_self hr⟩).mpr; intro y hy
      have H : dist y a ≤ r := hy
      linarith [dist_triangle x y a]

/-- **Collapsing a round ball subtracts its radius from each exterior radial coordinate.**
For a closed ball of radius $r\ge0$ centered at $a$ in a real normed space, the final radial map
has radius $\max(\|x-a\|-r,0)$ and preserves the radial direction wherever that radius is positive.

Source: Derived here for the disk case posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120. -/
theorem ball_formula (hr : 0 ≤ r) (x : E) : radial a (closedBall a r) 1 x =
    a + max (dist x a - r) 0 • normalize (x - a) := by simp [radial, radius, ball_distance hr]

lemma inverse_at [ProperSpace E] (hr : 0 ≤ r) (y : ↥({a}ᶜ : Set E)) :
    ((complement ((convex_closedBall a r).starConvex (mem_closedBall_self hr))
      (mem_closedBall_self hr) (isCompact_closedBall a r)).symm y).val =
      a + (dist y.val a + r) • normalize (y.val - a) := by
  let u := normalize (y.val - a)
  have hy : y.val ≠ a := y.property
  have hu : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr hy)
  let s := dist y.val a + r
  have hp : 0 < dist y.val a := dist_pos.mpr hy
  have hs : 0 < s := add_pos_of_pos_of_nonneg hp hr
  have hd : dist (a + s • u) a = s := by simp [dist_eq_norm, norm_smul, hu, hs.le]
  let z : ↥((closedBall a r)ᶜ : Set E) := ⟨a + s • u, by
    change ¬ dist (a + s • u) a ≤ r; rw [hd]; dsimp [s]; linarith⟩
  let e := complement ((convex_closedBall a r).starConvex (mem_closedBall_self hr))
    (mem_closedBall_self hr) (isCompact_closedBall a r)
  suffices eq : e z = y by exact congrArg Subtype.val (e.symm_apply_eq.mpr eq.symm)
  apply Subtype.ext; rw [show (e z).val = radial a (closedBall a r) 1 z.val from rfl,
    ball_formula hr]; change a + max (dist (a + s • u) a - r) 0 • normalize (a + s • u - a) = y.val
  rw [hd, show s - r = dist y.val a by dsimp [s]; ring, max_eq_left hp.le]
  simp [normalize_smul_of_pos hs, normalize_eq_self_of_norm_eq_one hu, u, dist_eq_norm]

end Topology.StarCollapse

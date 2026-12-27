/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EllipticBilliard.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Decomposing the sides of a confocal billiard

Exchanging the parameters on the two ellipses preserves their distance because
the differences of the squared semiaxes agree. Thus both parts of a side can
be evaluated by the same function on successive half-steps.
-/

@[expose] public section

open Real
open MathlibExt.Dynamics.EllipticBilliardPonceletShared

namespace MathlibExt.Dynamics.EllipticBilliard

variable {a b A B lam : ℝ} {N : ℕ}

/-- If the two differences of squared semiaxes coincide, exchanging the eccentric
anomalies preserves the distance between the two parametrized points. -/
lemma spanLength_swap (hc : a ^ 2 - A ^ 2 = b ^ 2 - B ^ 2) (t u : ℝ) :
    spanLength a b A B t u = spanLength a b A B u t := by
  unfold spanLength euclidDist ellipsePoint
  congr 1
  dsimp only
  linear_combination (cos t ^ 2 - cos u ^ 2) * hc +
    (b ^ 2 - B ^ 2) * (sin_sq_add_cos_sq t) - (b ^ 2 - B ^ 2) * (sin_sq_add_cos_sq u)

/-- Simultaneously taking the antipodes preserves the segment length. -/
lemma spanLength_add_pi (a b A B t u : ℝ) :
    spanLength a b A B (t + π) (u + π) = spanLength a b A B t u := by
  unfold spanLength euclidDist ellipsePoint
  rw [cos_add_pi, cos_add_pi, sin_add_pi, sin_add_pi]
  congr 1
  dsimp only
  ring

private lemma dist_swap (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  unfold euclidDist
  rw [sub_sq_comm p.1, sub_sq_comm p.2]

private lemma dist_of_mix (p q : ℝ × ℝ) {r s : ℝ} (hs : 0 < s) (h : r + s = 1) :
    euclidDist (r • p + s • q) p = s * euclidDist p q := by
  unfold euclidDist
  have he := Real.sqrt_mul (sq_nonneg s) ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
  rw [Real.sqrt_sq hs.le] at he
  rw [← he]
  congr 1
  change (r * p.1 + s * q.1 - p.1) ^ 2 + (r * p.2 + s * q.2 - p.2) ^ 2 =
    s ^ 2 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
  rw [show r = 1 - s from eq_sub_of_add_eq h]
  ring

/-- Each contact lies inside its side, so its two subsegments add up to the side. -/
lemma side_eq_add (O : PonceletOrbit a b lam N) (i : ℕ) :
    euclidDist (O.vertex i) (O.vertex (i + 1)) = O.l i + O.r i := by
  have h : O.contact i ∈ openSegment ℝ (O.vertex i) (O.vertex (i + 1)) :=
    O.contact_mem_side i
  obtain ⟨r, s, hr, hs, hrs, he⟩ := h
  unfold PonceletOrbit.l PonceletOrbit.r
  rw [dist_swap (O.vertex (i + 1)), ← he, dist_of_mix _ _ hs hrs,
    add_comm (r • O.vertex i), dist_of_mix _ _ hr (by rw [add_comm, hrs]),
    dist_swap (O.vertex (i + 1)), ← add_mul, add_comm s r, hrs, one_mul]

/-- Suppose the two differences of squared semiaxes agree, one step from each
vertex gives its contact on the inner ellipse and two steps give the next vertex anomaly.
Then the two lengths along a side are consecutive values of the half-step length function. -/
lemma segment_formula (O : PonceletOrbit a b lam N) {F : ℝ → ℝ}
    (hc : a ^ 2 - A ^ 2 = b ^ 2 - B ^ 2)
    (hx : ∀ i, O.anomaly (i + 1) = F (F (O.anomaly i)))
    (hcontact : ∀ i, O.contact i = ellipsePoint A B (F (O.anomaly i))) (i : ℕ) :
    O.l i = spanLength a b A B (O.anomaly i) (F (O.anomaly i)) ∧
      O.r i = spanLength a b A B (F (O.anomaly i)) (F (F (O.anomaly i))) := by
  constructor
  · unfold PonceletOrbit.l
    rw [dist_swap, hcontact]
    rfl
  · unfold PonceletOrbit.r PonceletOrbit.vertex
    rw [hcontact, hx, spanLength_swap hc]
    rfl

end MathlibExt.Dynamics.EllipticBilliard

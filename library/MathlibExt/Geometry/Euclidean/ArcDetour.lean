/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.CurveLength
public import MathlibExt.Analysis.Complex.WindingNumber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arc and chord detours on the unit circle -/

@[expose] public section

noncomputable section

open Real

namespace ArcDetour

/-- The point at angle $a+\varepsilon t$ in radians on the unit circle with centre $c$.
For $\varepsilon=1$ the traversal is counterclockwise and for $\varepsilon=-1$ clockwise. -/
def arc (c : ℂ) (a ε t : ℝ) : ℂ := circleMap c 1 (a + ε * t)

/-- Starting at angle zero and moving counterclockwise through a full turn gives the
usual circle path of radius one, with time rescaled from $[0,1]$ to $[0,2\pi]$. -/
lemma arc_eq_circlePath (c : ℂ) (t : unitInterval) :
    arc c 0 1 (2 * π * t) = Complex.circlePath c 1 t := by
  simp [arc, Complex.circlePath]

/-- The length of the parametrized subarc between $s$ and $t$, measured by total variation
on the closed interval with these endpoints. This follows the given arc, not necessarily
the shorter arc between its endpoints. -/
def length (c : ℂ) (a ε s t : ℝ) : ℝ :=
  (eVariationOn (arc c a ε) (Set.uIcc s t)).toReal

/-- In either direction at unit angular speed, the length from parameter $s$ to parameter
$t\ge s$ is $t-s$ on the unit circle, including when $s=t$. -/
lemma length_eq (c : ℂ) (a ε s t : ℝ) (he : |ε| = 1) (hst : s ≤ t) :
    length c a ε s t = t - s := by
  have smooth : ContDiff ℝ 1 (arc c a ε) :=
    (contDiff_circleMap c 1).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have speed (u : ℝ) : ‖deriv (arc c a ε) u‖ = 1 := by
    have hd : HasDerivAt (fun v : ℝ ↦ a + ε * v) ε u := by
      simpa using ((hasDerivAt_id' u).const_mul ε).const_add a
    rw [show deriv (arc c a ε) u = ε • (circleMap 0 1 (a + ε * u) * Complex.I) from
      ((hasDerivAt_circleMap c 1 (a + ε * u)).scomp u hd).deriv]
    simp [Real.norm_eq_abs, he]
  rw [length, Set.uIcc_of_le hst,
    MetaMathlibExt.curve_length_eq_integral_norm_deriv hst smooth.contDiffOn]
  simp only [speed, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

/-- The endpoint distance of a unit-circle arc of angular measure $0<\theta<2\pi$
is $2\sin(\theta/2)$, also for clockwise and major arcs. -/
lemma chord (c : ℂ) (a ε θ : ℝ) (he : |ε| = 1) (ht : 0 < θ) (ht' : θ < 2 * π) :
    dist (arc c a ε θ) (arc c a ε 0) = 2 * sin (θ / 2) := by
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : cos (a + ε * θ - (a + ε * 0)) = cos θ := by
    rw [← Real.cos_abs]
    simp [abs_mul, he, abs_of_pos ht]
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hs.le)).mp
  rw [arc, arc, norm_circleMap_sub_circleMap_sq, hc,
    show cos θ = 1 - 2 * sin (θ / 2) ^ 2 by
      simpa only [mul_div_cancel₀ θ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        cos_two_mul_eq_one_sub (θ / 2)]
  ring

/-- **Comparing a circular arc with a detour along a chord.** On the unit circle with
centre $c$, traverse an arc of angular measure $0<\theta<2\pi$ from $q$ to $r$, starting
at angle $a$ and moving in either direction at unit angular speed. Let $p$ be the point
at parameter $\beta\in[0,\theta]$. If $\beta<\theta/2+\sin(\theta/2)$, then the subarc
from $p$ back to $q$ is shorter than going along the arc from $p$ to $r$ and then along
the chord from $r$ to $q$. Angles are in radians.

Source: [P. Bose, L. Devroye, M. Löffler, J. Snoeyink and V. Verma,
*Almost all Delaunay triangulations have stretch factor greater than $\pi/2$*
(§2, Observation 1 and Figure 2, p. 122)][bose2011delaunaystretch] (not read; unverified). -/
lemma detour (c : ℂ) (a ε θ β : ℝ) (he : |ε| = 1) (ht : 0 < θ) (ht' : θ < 2 * π)
    (hb : β ∈ Set.Icc 0 θ) (h : β < θ / 2 + sin (θ / 2)) :
    length c a ε 0 β < length c a ε β θ + dist (arc c a ε θ) (arc c a ε 0) := by
  rw [length_eq _ _ _ _ _ he hb.1, length_eq _ _ _ _ _ he hb.2, chord c a ε θ he ht ht']
  linarith

end ArcDetour

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two Hadley cells with displaced heating

Both cells share an ascent temperature. To check a proposed set of three latitudes,
compare the temperatures inferred from the outer edges and the two heat budgets.
-/

open MeasureTheory Real Set

namespace EarthScience

/-- **Equal-area closure for Hadley cells with off-equatorial heating.**
Consider a steady dry axisymmetric Boussinesq atmosphere with two overturning cells,
hydrostatic and gradient-wind balance, and zero surface zonal wind. The radius $a$,
rotation rate $\Omega$, gravitational acceleration $g$, tropospheric depth $H$,
reference potential temperature $\theta_0$, fractional contrast $\Delta$ and common
Newtonian relaxation time $\tau$ are positive. Use metres, seconds and kelvins.
Latitude in radians increases toward the summer pole. The forcing maximum is at
$0<\varphi_m<\pi/2$.

Temperatures are depth means $H^{-1}\int_0^H\theta(\varphi,z)\,dz$ of vertically
integrable profiles, with height measured from the surface. Outside the cells use
$E=\theta_0[1+(\Delta/3)(1-3(\sin\varphi-\sin\varphi_m)^2)]$.
The ascending column has zero zonal wind. Conservation of axial angular momentum
aloft gives both cells the same profile
$M=T-\theta_0\Omega^2a^2(\cos^2\varphi_a-\cos^2\varphi)^2/(2gH\cos^2\varphi)$.

The unknowns are the winter edge, ascent, summer edge and ascent temperature $T$
with $-\pi/2<\varphi_w<0<\varphi_a<\varphi_s<\pi/2$ and $T$ real. Match $M$ to
$E$ at the two outer edges. Integrate $(M-E)\cos\varphi$ separately from winter
edge to ascent and from ascent to summer edge. Both integrals must vanish. The
constant relaxation time cancels. No matching condition is imposed at ascent.

Sources:
- [S. A. Hill, S. Bordoni and J. L. Mitchell, *Axisymmetric Constraints on
Cross-Equatorial Hadley Cell Extent* (arXiv:1810.11105v2, §§1–2, (1b)–(1e) and
(2a)–(2b), pp. 2–3, §3, (6), p. 5, §3b(1), (8)–(9), p. 6, §3c, pp. 7–8)][hill2019crossEquatorial]
for the balance assumptions, both profiles and the closure.
- [I. Guendelman and Y. Kaspi, *An Axisymmetric Limit for the Width of the Hadley
Cell on Planets With Large Obliquity and Long Seasonality* (arXiv:1903.11656v1, §2,
(5)–(6), p. 5)][guendelman2018hadley] for the two weighted integrals only. -/
@[expose] public def OffEquatorialEqualAreaClosure
    (a Ω g H θ₀ Δ τ φm φw φa φs T : ℝ) : Prop :=
  let E := fun φ => θ₀ * (1 + Δ / 3 * (1 - 3 * (sin φ - sin φm) ^ 2))
  let M := fun φ => T - θ₀ * (Ω ^ 2 * a ^ 2 / (2 * g * H)) *
    ((cos φa ^ 2 - cos φ ^ 2) ^ 2 / cos φ ^ 2)
  (0 < a ∧ 0 < Ω ∧ 0 < g ∧ 0 < H ∧ 0 < θ₀ ∧ 0 < Δ ∧ 0 < τ) ∧
    (0 < φm ∧ φm < π / 2) ∧
    (-(π / 2) < φw ∧ φw < 0 ∧ 0 < φa ∧ φa < φs ∧ φs < π / 2) ∧
    (M φw = E φw ∧ M φs = E φs) ∧
    (∫ φ in φw..φa, (M φ - E φ) * cos φ) = 0 ∧
    (∫ φ in φa..φs, (M φ - E φ) * cos φ) = 0

/-- **Ascent temperature from each Hadley cell.** In the model
`OffEquatorialEqualAreaClosure`, let $B$ be the depth-mean equilibrium temperature
plus the angular-momentum temperature drop from ascent. Use summer-positive radians.
The criterion retains $a,\Omega,g,H,\theta_0,\Delta,\tau>0$, $0<\varphi_m<\pi/2$
and $-\pi/2<\varphi_w<0<\varphi_a<\varphi_s<\pi/2$. Under these conditions
the closure holds exactly when the real ascent temperature $T$ equals all four
values below, with each mean weighted by $\cos\varphi$.

* $B$ at the winter and summer edges.
* The mean of $B$ from winter edge to ascent and its mean from ascent to summer edge.

This criterion is derived here by integrating the term $T\cos\varphi$.
Each mean determines the same $T$ for a solution with these three latitudes. -/
public theorem OffEquatorialEqualAreaClosure.reduce
    (a Ω g H θ₀ Δ τ φm φw φa φs T : ℝ) :
    let B := fun φ => θ₀ * (1 + Δ / 3 * (1 - 3 * (sin φ - sin φm) ^ 2)) +
      θ₀ * (Ω ^ 2 * a ^ 2 / (2 * g * H)) * ((cos φa ^ 2 - cos φ ^ 2) ^ 2 / cos φ ^ 2)
    let W := fun l r => (∫ φ in l..r, B φ * cos φ) / (sin r - sin l)
    OffEquatorialEqualAreaClosure a Ω g H θ₀ Δ τ φm φw φa φs T ↔
      (0 < a ∧ 0 < Ω ∧ 0 < g ∧ 0 < H ∧ 0 < θ₀ ∧ 0 < Δ ∧ 0 < τ) ∧
      (0 < φm ∧ φm < π / 2) ∧
      (-(π / 2) < φw ∧ φw < 0 ∧ 0 < φa ∧ φa < φs ∧ φs < π / 2) ∧
      (T = B φw ∧ T = B φs) ∧ T = W φw φa ∧ T = W φa φs := by
  let E := fun φ => θ₀ * (1 + Δ / 3 * (1 - 3 * (sin φ - sin φm) ^ 2))
  let P := fun φ => θ₀ * (Ω ^ 2 * a ^ 2 / (2 * g * H)) *
    ((cos φa ^ 2 - cos φ ^ 2) ^ 2 / cos φ ^ 2)
  let B := fun φ => E φ + P φ
  have cell (l r : ℝ) (hl : -(π / 2) < l) (hlr : l < r) (hr : r < π / 2) :
      (∫ φ in l..r, (T - P φ - E φ) * cos φ) = 0 ↔
        T = (∫ φ in l..r, B φ * cos φ) / (sin r - sin l) := by
    have hsin : 0 < sin r - sin l :=
      sub_pos.mpr (Real.sin_lt_sin_of_lt_of_le_pi_div_two hl.le hr.le hlr)
    have hden : ∀ x ∈ Icc l r, cos x ^ 2 ≠ 0 := by
      intro x hx
      exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo
        ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩).ne'
    have hnum : ContinuousOn (fun x => (cos φa ^ 2 - cos x ^ 2) ^ 2) (Icc l r) := by
      fun_prop
    have hsq : ContinuousOn (fun x => cos x ^ 2) (Icc l r) := by fun_prop
    have hp : ContinuousOn P (Icc l r) := continuousOn_const.mul (hnum.div₀ hsq hden)
    have he : Continuous E := by
      unfold E
      fun_prop
    have hb : ContinuousOn B (Icc l r) := he.continuousOn.add hp
    have hi : IntervalIntegrable (fun φ => B φ * cos φ) volume l r :=
      ContinuousOn.intervalIntegrable_of_Icc hlr.le (hb.mul Real.continuousOn_cos)
    have ht : IntervalIntegrable (fun φ => T * cos φ) volume l r :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable l r
    have hsplit : (fun φ => (T - P φ - E φ) * cos φ) =
        (fun φ => T * cos φ - B φ * cos φ) := by
      funext φ
      dsimp only [B]
      ring
    rw [hsplit, intervalIntegral.integral_sub ht hi, intervalIntegral.integral_const_mul,
      integral_cos, sub_eq_zero, eq_div_iff hsin.ne']
  dsimp only [OffEquatorialEqualAreaClosure]
  refine and_congr_right fun _ => ?_
  refine and_congr_right fun _ => ?_
  refine and_congr_right fun h => ?_
  obtain ⟨hw, hw0, ha, has, hs⟩ := h
  have hwa := hw0.trans ha
  refine and_congr (and_congr sub_eq_iff_eq_add sub_eq_iff_eq_add) ?_
  exact and_congr (cell φw φa hw hwa (has.trans hs)) (cell φa φs (hw.trans hwa) has hs)

/-- **The two outer edges cannot be reflections across the equator.**
Assume `OffEquatorialEqualAreaClosure` with $a,\Omega,g,H,\theta_0,\Delta,\tau>0$,
$0<\varphi_m<\pi/2$ and $-\pi/2<\varphi_w<0<\varphi_a<\varphi_s<\pi/2$ in
summer-positive radians. The winter edge differs from the negative of the summer
edge. Derived here from the two edge matches, the even interior profile and the
strictly larger equilibrium temperature on the summer side at opposite latitudes. -/
public theorem OffEquatorialEqualAreaClosure.asymmetric
    {a Ω g H θ₀ Δ τ φm φw φa φs T : ℝ}
    (h : OffEquatorialEqualAreaClosure a Ω g H θ₀ Δ τ φm φw φa φs T) :
    φw ≠ -φs := by
  dsimp only [OffEquatorialEqualAreaClosure] at h
  obtain ⟨⟨_, _, _, _, ht, hd, _⟩, ⟨hm, hm'⟩, ⟨_, _, ha, has, hs⟩,
    ⟨hw, he⟩, _, _⟩ := h
  intro hop
  have hmpos := Real.sin_pos_of_pos_of_lt_pi hm (hm'.trans (half_lt_self Real.pi_pos))
  have hspos := Real.sin_pos_of_pos_of_lt_pi (ha.trans has) (hs.trans (half_lt_self Real.pi_pos))
  have hp : 0 < 4 * θ₀ * Δ * sin φm * sin φs :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) ht) hd) hmpos) hspos
  rw [hop, Real.cos_neg, Real.sin_neg] at hw
  apply hp.ne'
  calc
    4 * θ₀ * Δ * sin φm * sin φs =
        θ₀ * (1 + Δ / 3 * (1 - 3 * (sin φs - sin φm) ^ 2)) -
        θ₀ * (1 + Δ / 3 * (1 - 3 * (-sin φs - sin φm) ^ 2)) := by ring
    _ = 0 := sub_eq_zero.mpr (he.symm.trans hw)

end EarthScience

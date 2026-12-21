/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RadialDrift
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import MathlibExt.Topology.ConwayKnotShared
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Radial drift with a linear radial factor: a repelling unit circle

For the planar system $x' = y + (x^2 + y^2 - 1) x$, $y' = -x + (x^2 + y^2 - 1) y$
(`MathlibExt.Analysis.ODE.radialDriftField 1`), the unit circle is a periodic orbit that repels
on both sides: solutions starting inside spiral toward the origin, and the radius is unbounded
along solutions starting outside.

## Main results

* `WantedExt.Dynamics.RadialDriftUnitCircle.unitCircle_repels_on_both_sides`: the repelling unit
  circle, with the polar form of every solution and the monotonicity of its radius.
* `MathlibExt.Analysis.ODE.RadialDriftRepelling.curve`: the explicit solution from a point, with
  `hasDerivAt_curve`.
* `MathlibExt.Analysis.ODE.RadialDriftRepelling.normSq_mul_denom_eq`: along every solution from
  `p₀ = (x₀, y₀)`, the squared radius times `D(t) = ρ₀ + (1 - ρ₀) e^{2t}` equals
  `ρ₀ = x₀² + y₀²`.
* `MathlibExt.Analysis.ODE.RadialDriftRepelling.eq_polar`: every solution from `p₀ ≠ 0` is
  `(r(t) cos(φ₀ - t), r(t) sin(φ₀ - t))`, with `φ₀` the argument of `p₀`.

## Implementation notes

Along a solution the squared radius `ρ` satisfies `ρ' = 2 ρ (ρ - 1)`, so `G = ρ D - ρ₀` satisfies
the linear equation `G' = 2 ρ G` with `G(0) = 0`; Grönwall's inequality gives `G = 0`. Thus
`ρ = ρ₀ / D`, which gives the monotonicity, the limit inside and, outside, that `D` stays positive:
`D(0) = 1`, and a zero of `D` would force `ρ₀ = 0`. The angle comes from the two quantities
`(x cos t ∓ y sin t, x sin t + y cos t) / r`, whose derivatives vanish. The theorem keeps the full
name, statement and docstring of the target statement it proves, so it stays in the namespace
`WantedExt.Dynamics.RadialDriftUnitCircle`.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§8.4, Example 8.4.2, the
  discussion after Figure 8.11, p. 375) (not read; unverified)][lebl2026diffyqs]
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Topology
open MathlibExt.Analysis.ODE (radialDriftField)

namespace MathlibExt.Analysis.ODE.RadialDriftRepelling

/-- **Denominator of the explicit radius.** For an initial point $p_0 = (x_0, y_0)$ with
$\rho_0 = x_0^2 + y_0^2$, the function $D(t) = \rho_0 + (1 - \rho_0) e^{2t}$ of $t \in \mathbb{R}$.

Source: derived here. -/
noncomputable def denom (p₀ : ℝ × ℝ) (t : ℝ) : ℝ :=
  (p₀.1 ^ 2 + p₀.2 ^ 2) + (1 - (p₀.1 ^ 2 + p₀.2 ^ 2)) * Real.exp (2 * t)

/-- **Explicit solution of the radial-drift system with linear radial factor.** For an initial
point $p_0 = (x_0, y_0)$ and $t \in \mathbb{R}$, the point
$$D(t)^{-1/2} \bigl(x_0 \cos t + y_0 \sin t,\ y_0 \cos t - x_0 \sin t\bigr),$$
the clockwise rotation of $p_0$ by the angle $t$ scaled by $D(t)^{-1/2}$, where
$D(t) = \rho_0 + (1 - \rho_0) e^{2t}$ and $\rho_0 = x_0^2 + y_0^2$. It solves the system
$x' = y + (x^2 + y^2 - 1) x$, $y' = -x + (x^2 + y^2 - 1) y$ at every time with $D(t) > 0$.
At a time with $D(t) \le 0$ the point is $(0, 0)$, by the conventions $\sqrt{x} = 0$ for
$x \le 0$ and $0^{-1} = 0$.

Source: derived here. -/
noncomputable def curve (p₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((Real.sqrt (denom p₀ t))⁻¹ * (p₀.1 * Real.cos t + p₀.2 * Real.sin t),
    (Real.sqrt (denom p₀ t))⁻¹ * (p₀.2 * Real.cos t - p₀.1 * Real.sin t))

/-- **The explicit solution starts at the initial point.** For an initial point
$p_0 = (x_0, y_0)$, let $\rho_0 = x_0^2 + y_0^2$ and $D(t) = \rho_0 + (1 - \rho_0) e^{2t}$. The
point $D(t)^{-1/2} (x_0 \cos t + y_0 \sin t,\ y_0 \cos t - x_0 \sin t)$ equals $p_0$ at $t = 0$.

Source: derived here. -/
theorem curve_zero (p₀ : ℝ × ℝ) : curve p₀ 0 = p₀ := by
  simp [curve, denom]

/-- **Squared radius of the explicit solution.** For an initial point $p_0 = (x_0, y_0)$, let
$\rho_0 = x_0^2 + y_0^2$, $D(t) = \rho_0 + (1 - \rho_0) e^{2t}$ and
$(x(t), y(t)) = D(t)^{-1/2} (x_0 \cos t + y_0 \sin t,\ y_0 \cos t - x_0 \sin t)$. At every time
$t$ with $D(t) > 0$, $x(t)^2 + y(t)^2 = \rho_0 / D(t)$.

Source: derived here. -/
theorem curve_normSq (p₀ : ℝ × ℝ) {t : ℝ} (ht : 0 < denom p₀ t) :
    (curve p₀ t).1 ^ 2 + (curve p₀ t).2 ^ 2 = (p₀.1 ^ 2 + p₀.2 ^ 2) / denom p₀ t := by
  have hs : Real.sqrt (denom p₀ t) ^ 2 = denom p₀ t := Real.sq_sqrt ht.le
  have hs0 : Real.sqrt (denom p₀ t) ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have htrig := Real.sin_sq_add_cos_sq t
  simp only [curve]
  field_simp
  rw [hs]
  linear_combination (p₀.1 ^ 2 + p₀.2 ^ 2) * denom p₀ t * htrig

/-- **The explicit solution solves the system.** For an initial point $p_0 = (x_0, y_0)$, let
$\rho_0 = x_0^2 + y_0^2$, $D(t) = \rho_0 + (1 - \rho_0) e^{2t}$ and
$\gamma(t) = D(t)^{-1/2} (x_0 \cos t + y_0 \sin t,\ y_0 \cos t - x_0 \sin t)$. At every time
$t$ with $D(t) > 0$, $\gamma$ has derivative at $t$ equal to the field
$(y + (x^2 + y^2 - 1) x,\ -x + (x^2 + y^2 - 1) y)$ at $(x, y) = \gamma(t)$.

Source: derived here. -/
theorem hasDerivAt_curve (p₀ : ℝ × ℝ) {t : ℝ} (ht : 0 < denom p₀ t) :
    HasDerivAt (curve p₀) (radialDriftField 1 (curve p₀ t)) t := by
  set a : ℝ := p₀.1 ^ 2 + p₀.2 ^ 2 with ha
  set S : ℝ := Real.sqrt (denom p₀ t) with hSdef
  set c₁ : ℝ := p₀.1 * Real.cos t + p₀.2 * Real.sin t with hc₁
  set c₂ : ℝ := p₀.2 * Real.cos t - p₀.1 * Real.sin t with hc₂
  have hS0 : S ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hS2 : S ^ 2 = a + (1 - a) * Real.exp (2 * t) := Real.sq_sqrt ht.le
  have hc : c₁ ^ 2 + c₂ ^ 2 = a := by
    have htrig := Real.sin_sq_add_cos_sq t
    simp only [hc₁, hc₂, ha]
    linear_combination (p₀.1 ^ 2 + p₀.2 ^ 2) * htrig
  have hD : HasDerivAt (denom p₀) ((1 - a) * Real.exp (2 * t) * 2) t := by
    have h := (((hasDerivAt_id t).const_mul 2).exp.const_mul (1 - a)).const_add a
    have he : denom p₀ = fun s => a + (1 - a) * Real.exp (2 * id s) := by
      funext s
      simp [denom, ha]
    rw [he]
    convert h using 1
    simp only [id, mul_one]
    ring
  have hL := (hD.sqrt ht.ne').inv hS0
  have hcos₁ : HasDerivAt (fun s => p₀.1 * Real.cos s + p₀.2 * Real.sin s) c₂ t := by
    have := ((Real.hasDerivAt_cos t).const_mul p₀.1).add ((Real.hasDerivAt_sin t).const_mul p₀.2)
    convert this using 1
    simp only [hc₂]
    ring
  have hcos₂ : HasDerivAt (fun s => p₀.2 * Real.cos s - p₀.1 * Real.sin s) (-c₁) t := by
    have := ((Real.hasDerivAt_cos t).const_mul p₀.2).sub ((Real.hasDerivAt_sin t).const_mul p₀.1)
    convert this using 1
    simp only [hc₁]
    ring
  refine ((hL.mul hcos₁).prodMk (hL.mul hcos₂)).congr_deriv ?_
  have hcur : curve p₀ t = (S⁻¹ * c₁, S⁻¹ * c₂) := rfl
  rw [hcur]
  simp only [radialDriftField, pow_one, Prod.mk.injEq, Pi.inv_apply, ← hSdef, ← hc₁, ← hc₂]
  have he2 : (1 - a) * Real.exp (2 * t) = S ^ 2 - a := by rw [hS2]; ring
  constructor
  · field_simp
    rw [he2]
    linear_combination (-c₁) * hc
  · field_simp
    rw [he2]
    linear_combination (-c₂) * hc

/-- **The squared radius along a solution.** Let $\gamma(u) = (x(u), y(u))$ be a curve in the
plane and $\rho(u) = x(u)^2 + y(u)^2$ its squared radius. If $\gamma$ has derivative, within a set
$s$ at a time $t$, equal to the field $(y + (x^2 + y^2 - 1) x,\ -x + (x^2 + y^2 - 1) y)$ at
$(x, y) = \gamma(t)$, then $\rho$ has derivative $2 \rho(t) (\rho(t) - 1)$ at $t$, within the same
set.

Source: derived here. -/
theorem hasDerivWithinAt_normSq {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (radialDriftField 1 (γ t)) s t) :
    HasDerivWithinAt (fun u => (γ u).1 ^ 2 + (γ u).2 ^ 2)
      (2 * ((γ t).1 ^ 2 + (γ t).2 ^ 2) * ((γ t).1 ^ 2 + (γ t).2 ^ 2 - 1)) s t := by
  have h₁ : HasDerivWithinAt (fun u => (γ u).1) (radialDriftField 1 (γ t)).1 s t := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t hγ
    simpa [Function.comp_def] using this
  have h₂ : HasDerivWithinAt (fun u => (γ u).2) (radialDriftField 1 (γ t)).2 s t := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t hγ
    simpa [Function.comp_def] using this
  convert (h₁.pow 2).add (h₂.pow 2) using 1
  simp only [radialDriftField, pow_one, Nat.cast_ofNat]
  ring

/-- **A conserved quantity along solutions.** Let $\gamma(t) = (x(t), y(t))$ solve the system
$x' = y + (x^2 + y^2 - 1) x$, $y' = -x + (x^2 + y^2 - 1) y$ on $[0, T]$ (one-sided derivatives at
the ends), with $\gamma(0) = p_0 = (x_0, y_0)$, and let $\rho_0 = x_0^2 + y_0^2$ and
$D(t) = \rho_0 + (1 - \rho_0) e^{2t}$. Then the squared radius $\rho(t) = x(t)^2 + y(t)^2$
satisfies $\rho(t) \, D(t) = \rho_0$ for every $t \in [0, T]$. For $T < 0$ the interval is empty
and the claim is vacuous.

Source: derived here, with Mathlib's `norm_le_gronwallBound_of_norm_deriv_right_le` and
`gronwallBound_ε0_δ0`. -/
theorem normSq_mul_denom_eq {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ((γ t).1 ^ 2 + (γ t).2 ^ 2) * denom (γ 0) t = (γ 0).1 ^ 2 + (γ 0).2 ^ 2 := by
  set ρ : ℝ → ℝ := fun u => (γ u).1 ^ 2 + (γ u).2 ^ 2 with hρ
  set ρ₀ : ℝ := (γ 0).1 ^ 2 + (γ 0).2 ^ 2 with hρ₀
  set G : ℝ → ℝ := fun u => ρ u * denom (γ 0) u - ρ₀ with hG
  have hρ' : ∀ t ∈ Icc 0 T, HasDerivWithinAt ρ (2 * ρ t * (ρ t - 1)) (Icc 0 T) t :=
    fun t ht => hasDerivWithinAt_normSq (hγ t ht)
  have hD : ∀ t, HasDerivAt (denom (γ 0)) ((1 - ρ₀) * Real.exp (2 * t) * 2) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul 2).exp.const_mul (1 - ρ₀)).const_add ρ₀
    have he : denom (γ 0) = fun s => ρ₀ + (1 - ρ₀) * Real.exp (2 * id s) := by
      funext s
      simp [denom, hρ₀]
    rw [he]
    convert h using 1
    simp only [id, mul_one]
    ring
  have hG' : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (2 * ρ t * G t) (Icc 0 T) t := by
    intro t ht
    have h := ((hρ' t ht).mul (hD t).hasDerivWithinAt).sub_const ρ₀
    convert h using 1
    simp only [hG, denom, hρ₀]
    ring
  have hρc : ContinuousOn ρ (Icc 0 T) := fun t ht => (hρ' t ht).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hρc
  have hGc : ContinuousOn G (Icc 0 T) :=
    (hρc.mul (fun t _ => (hD t).continuousAt.continuousWithinAt)).sub continuousOn_const
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le (f := G)
    (f' := fun t => 2 * ρ t * G t) (δ := 0) (K := 2 * C) (ε := 0) hGc
    (fun t ht => (hG' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (by simp [hG, hρ, denom, hρ₀]) (fun t ht => by
      have := hC t (Ico_subset_Icc_self ht)
      simp only [Real.norm_eq_abs, abs_mul, add_zero] at this ⊢
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (G t), abs_nonneg (ρ t)])
  intro t ht
  have h0 := hbound t ht
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at h0
  simpa [hG, sub_eq_zero] using h0

/-- **The denominator stays positive along a solution.** Let $\gamma$ solve the system
$x' = y + (x^2 + y^2 - 1) x$, $y' = -x + (x^2 + y^2 - 1) y$ on $[0, T]$ (one-sided derivatives at
the ends), with $\gamma(0) = p_0 = (x_0, y_0) \ne 0$, and let $\rho_0 = x_0^2 + y_0^2$ and
$D(t) = \rho_0 + (1 - \rho_0) e^{2t}$. Then $D(t) > 0$ for every $t \in [0, T]$.

Source: derived here, with Mathlib's `intermediate_value_Icc'`. -/
theorem denom_pos {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Icc 0 T))
    (h0 : 0 < (γ 0).1 ^ 2 + (γ 0).2 ^ 2) : ∀ t ∈ Icc 0 T, 0 < denom (γ 0) t := by
  intro t ht
  have hcons := normSq_mul_denom_eq hγ
  by_contra hneg
  replace hneg : denom (γ 0) t ≤ 0 := not_lt.mp hneg
  have hcont : ContinuousOn (denom (γ 0)) (Icc 0 t) := by
    apply Continuous.continuousOn
    unfold denom
    fun_prop
  have hmem : (0 : ℝ) ∈ Icc (denom (γ 0) t) (denom (γ 0) 0) := ⟨hneg, by simp [denom]⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 hcont hmem
  have := hcons c ⟨hc.1, hc.2.trans ht.2⟩
  rw [hc0, mul_zero] at this
  linarith

/-- **Polar form of a solution.** Let $\gamma(t) = (x(t), y(t))$ solve the system
$x' = y + (x^2 + y^2 - 1) x$, $y' = -x + (x^2 + y^2 - 1) y$ on $[0, T]$ (one-sided derivatives at
the ends), with $\gamma(0) = p_0 = (x_0, y_0) \ne 0$, and let $\varphi_0$ be the argument of
$x_0 + i y_0$ (the principal argument, in $(-\pi, \pi]$). Then for every $t \in [0, T]$,
$$\gamma(t) = \bigl(r(t) \cos(\varphi_0 - t),\ r(t) \sin(\varphi_0 - t)\bigr), \qquad
r(t) = \sqrt{x(t)^2 + y(t)^2}.$$

Source: derived here. -/
theorem eq_polar {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Icc 0 T))
    (h0 : 0 < (γ 0).1 ^ 2 + (γ 0).2 ^ 2) :
    ∀ t ∈ Icc 0 T, γ t =
      (Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2) * Real.cos (Complex.arg ⟨(γ 0).1, (γ 0).2⟩ - t),
        Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2) * Real.sin (Complex.arg ⟨(γ 0).1, (γ 0).2⟩ - t)) := by
  set ρ : ℝ → ℝ := fun u => (γ u).1 ^ 2 + (γ u).2 ^ 2 with hρ
  set ρ₀ : ℝ := (γ 0).1 ^ 2 + (γ 0).2 ^ 2 with hρ₀
  have hpos : ∀ t ∈ Icc 0 T, 0 < ρ t := by
    intro t ht
    have h1 := normSq_mul_denom_eq hγ t ht
    have h2 := denom_pos hγ h0 t ht
    by_contra hle
    replace hle : ρ t ≤ 0 := not_lt.mp hle
    have : ρ t * denom (γ 0) t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h2.le
    simp only [hρ] at this
    linarith
  set A : ℝ → ℝ := fun u =>
    ((γ u).1 * Real.cos u - (γ u).2 * Real.sin u) / Real.sqrt (ρ u) with hA
  set B : ℝ → ℝ := fun u =>
    ((γ u).1 * Real.sin u + (γ u).2 * Real.cos u) / Real.sqrt (ρ u) with hB
  have hderiv : ∀ u ∈ Icc 0 T, HasDerivWithinAt A 0 (Icc 0 T) u ∧
      HasDerivWithinAt B 0 (Icc 0 T) u := by
    intro u hu
    have hγu := hγ u hu
    have h₁ : HasDerivWithinAt (fun v => (γ v).1) (radialDriftField 1 (γ u)).1 (Icc 0 T) u := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ u)).comp_hasDerivWithinAt u hγu
      simpa [Function.comp_def] using this
    have h₂ : HasDerivWithinAt (fun v => (γ v).2) (radialDriftField 1 (γ u)).2 (Icc 0 T) u := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ u)).comp_hasDerivWithinAt u hγu
      simpa [Function.comp_def] using this
    have hρu := hpos u hu
    have hr := (hasDerivWithinAt_normSq hγu).sqrt hρu.ne'
    have hr0 : Real.sqrt (ρ u) ≠ 0 := (Real.sqrt_pos.2 hρu).ne'
    have hr2 : Real.sqrt (ρ u) ^ 2 = ρ u := Real.sq_sqrt hρu.le
    have hcos := (Real.hasDerivAt_cos u).hasDerivWithinAt (s := Icc 0 T)
    have hsin := (Real.hasDerivAt_sin u).hasDerivWithinAt (s := Icc 0 T)
    have key : ∀ (x y c sn x' y' R : ℝ), R ≠ 0 → R ^ 2 = x ^ 2 + y ^ 2 →
        x' = y + (x ^ 2 + y ^ 2 - 1) * x → y' = -x + (x ^ 2 + y ^ 2 - 1) * y →
        ((x' * c + x * -sn - (y' * sn + y * c)) * R -
            (x * c - y * sn) * (2 * (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 - 1) / (2 * R))) / R ^ 2 = 0 ∧
        ((x' * sn + x * c + (y' * c + y * -sn)) * R -
            (x * sn + y * c) * (2 * (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 - 1) / (2 * R))) /
          R ^ 2 = 0 := by
      intro x y c sn x' y' R hR0 hR2 hx' hy'
      constructor
      · rw [div_eq_zero_iff]
        left
        field_simp
        rw [hx', hy', ← hR2]
        ring
      · rw [div_eq_zero_iff]
        left
        field_simp
        rw [hx', hy', ← hR2]
        ring
    have hR2 : Real.sqrt ((γ u).1 ^ 2 + (γ u).2 ^ 2) ^ 2 = (γ u).1 ^ 2 + (γ u).2 ^ 2 := hr2
    have hR0 : Real.sqrt ((γ u).1 ^ 2 + (γ u).2 ^ 2) ≠ 0 := hr0
    obtain ⟨kA, kB⟩ := key (γ u).1 (γ u).2 (Real.cos u) (Real.sin u)
      (radialDriftField 1 (γ u)).1 (radialDriftField 1 (γ u)).2 _ hR0 hR2
      (by simp [radialDriftField]) (by simp [radialDriftField])
    constructor
    · have h := ((h₁.mul hcos).sub (h₂.mul hsin)).div hr hr0
      convert h using 1
      rw [← kA]
      simp only [Pi.mul_apply, Pi.sub_apply]
    · have h := ((h₁.mul hsin).add (h₂.mul hcos)).div hr hr0
      convert h using 1
      rw [← kB]
      simp only [Pi.mul_apply, Pi.add_apply]
  have hconst : ∀ t ∈ Icc 0 T, A t = A 0 ∧ B t = B 0 := by
    intro t ht
    have hAc : ContinuousOn A (Icc 0 T) := fun u hu => (hderiv u hu).1.continuousWithinAt
    have hBc : ContinuousOn B (Icc 0 T) := fun u hu => (hderiv u hu).2.continuousWithinAt
    have hnhds : ∀ x ∈ Ico 0 T, Icc 0 T ∈ 𝓝[≥] x := fun x hx =>
      mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)
    exact ⟨constant_of_has_deriv_right_zero hAc
        (fun x hx => ((hderiv x (Ico_subset_Icc_self hx)).1).mono_of_mem_nhdsWithin
          (hnhds x hx)) t ht,
      constant_of_has_deriv_right_zero hBc
        (fun x hx => ((hderiv x (Ico_subset_Icc_self hx)).2).mono_of_mem_nhdsWithin
          (hnhds x hx)) t ht⟩
  set z₀ : ℂ := ⟨(γ 0).1, (γ 0).2⟩ with hz₀
  have hnorm : ‖z₀‖ = Real.sqrt ρ₀ := by
    rw [Complex.norm_def, Complex.normSq_mk, hρ₀]
    congr 1
    ring
  have hρ₀s : 0 < Real.sqrt ρ₀ := Real.sqrt_pos.2 h0
  have hz : z₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    linarith
  have hcosφ : Real.cos (Complex.arg z₀) = (γ 0).1 / Real.sqrt ρ₀ := by
    rw [Complex.cos_arg hz, hnorm]
  have hsinφ : Real.sin (Complex.arg z₀) = (γ 0).2 / Real.sqrt ρ₀ := by
    rw [Complex.sin_arg, hnorm]
  have hA0 : A 0 = (γ 0).1 / Real.sqrt ρ₀ := by simp [hA, hρ, hρ₀]
  have hB0 : B 0 = (γ 0).2 / Real.sqrt ρ₀ := by simp [hB, hρ, hρ₀]
  intro t ht
  obtain ⟨hAt, hBt⟩ := hconst t ht
  have hR : 0 < Real.sqrt (ρ t) := Real.sqrt_pos.2 (hpos t ht)
  have e1 : (γ t).1 * Real.cos t - (γ t).2 * Real.sin t =
      Real.sqrt (ρ t) * Real.cos (Complex.arg z₀) := by
    have h : A t = Real.cos (Complex.arg z₀) := by rw [hAt, hA0, hcosφ]
    simp only [hA] at h
    field_simp at h
    linarith
  have e2 : (γ t).1 * Real.sin t + (γ t).2 * Real.cos t =
      Real.sqrt (ρ t) * Real.sin (Complex.arg z₀) := by
    have h : B t = Real.sin (Complex.arg z₀) := by rw [hBt, hB0, hsinφ]
    simp only [hB] at h
    field_simp at h
    linarith
  have htrig := Real.sin_sq_add_cos_sq t
  simp only [hρ] at e1 e2
  refine Prod.ext ?_ ?_
  · simp only
    rw [Real.cos_sub]
    linear_combination (Real.cos t) * e1 + (Real.sin t) * e2 - (γ t).1 * htrig
  · simp only
    rw [Real.sin_sub]
    linear_combination (Real.cos t) * e2 - (Real.sin t) * e1 - (γ t).2 * htrig

end MathlibExt.Analysis.ODE.RadialDriftRepelling

namespace WantedExt.Dynamics.RadialDriftUnitCircle

open Filter Set Topology
open MathlibExt.Analysis.ODE (radialDriftField)
open MathlibExt.Analysis.ODE.PlanarFlowStability (IsPeriodicOrbit)
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (circle1)
open MathlibExt.Analysis.ODE.RadialDriftRepelling

/-- **A periodic unit circle that repels on both sides.** Consider instead the real planar
system
$$x' = y + (x^2 + y^2 - 1) x, \qquad y' = -x + (x^2 + y^2 - 1) y,$$
and write $r = \sqrt{x^2 + y^2}$ for the distance of a point $(x, y)$ to the origin. A solution
on an interval of times $t \ge 0$ containing $0$ is a curve whose velocity at each time of the
interval is the field, one-sided at the ends of the interval.

* The unit circle $x^2 + y^2 = 1$ is a periodic orbit, traced by $(\sin t, \cos t)$.
* The origin is stationary.
* From every initial point of radius $r_0$ with $0 < r_0 < 1$ there is a solution for all
  $t \ge 0$, and every such solution spirals toward the stationary origin in forward time: it
  is $(r(t) \cos(\varphi_0 - t), r(t) \sin(\varphi_0 - t))$ for some angle $\varphi_0$, with
  $r$ strictly decreasing, and it tends to the origin as $t \to \infty$.
* From every initial point of radius $r_0 > 1$, every solution on an interval $[0, T]$ moves
  outward, in the same form with $r$ strictly increasing on $[0, T]$, and the radius is
  unbounded along the solutions from that point: for every $M$ there is a solution from that
  point on some interval $[0, T]$ whose radius exceeds $M$ at time $T$.

So the unit circle is a repelling limit cycle.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§8.4,
Example 8.4.2, the discussion after Figure 8.11, p. 375)][lebl2026diffyqs], which describes these
behaviors in words. The source does not prove them, and it does not give the polar form with the
angle $\varphi_0 - t$. -/
theorem unitCircle_repels_on_both_sides :
    let r : ℝ × ℝ → ℝ := fun p => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    IsPeriodicOrbit (radialDriftField 1) univ (fun t => (Real.sin t, Real.cos t)) ∧
    range (fun t => (Real.sin t, Real.cos t)) = circle1 ∧
    radialDriftField 1 0 = 0 ∧
    (∀ p₀ : ℝ × ℝ, 0 < r p₀ → r p₀ < 1 →
      (∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧ IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Ici 0)) ∧
      ∀ γ : ℝ → ℝ × ℝ, γ 0 = p₀ → IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Ici 0) →
        StrictAntiOn (fun t => r (γ t)) (Ici 0) ∧
        Tendsto γ atTop (𝓝 0) ∧
        ∃ φ₀ : ℝ, ∀ t ∈ Ici (0 : ℝ),
          γ t = (r (γ t) * Real.cos (φ₀ - t), r (γ t) * Real.sin (φ₀ - t))) ∧
    (∀ p₀ : ℝ × ℝ, 1 < r p₀ →
      (∀ (T : ℝ) (γ : ℝ → ℝ × ℝ), γ 0 = p₀ →
        IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Icc 0 T) →
          StrictMonoOn (fun t => r (γ t)) (Icc 0 T) ∧
          ∃ φ₀ : ℝ, ∀ t ∈ Icc 0 T,
            γ t = (r (γ t) * Real.cos (φ₀ - t), r (γ t) * Real.sin (φ₀ - t))) ∧
      ∀ M : ℝ, ∃ T : ℝ, 0 ≤ T ∧ ∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧
        IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Icc 0 T) ∧ M < r (γ T)) := by
  intro r
  refine ⟨⟨fun t => ?_, fun _ => mem_univ _, ⟨2 * Real.pi, by positivity, fun t => ?_⟩,
    ⟨Real.pi, ?_⟩⟩, ?_, by simp [radialDriftField], ?_, ?_⟩
  · -- The circle is traced by a solution.
    have h := (Real.hasDerivAt_sin t).prodMk (Real.hasDerivAt_cos t)
    convert h using 1
    simp [radialDriftField, Real.sin_sq_add_cos_sq]
  · simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · norm_num
  · -- The traced set is the unit circle.
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      simp [circle1, Real.sin_sq_add_cos_sq]
    · intro hp
      have hp' : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
      set z : ℂ := ⟨p.2, p.1⟩ with hz
      have hnorm : ‖z‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk]
        rw [show p.2 * p.2 + p.1 * p.1 = 1 by linear_combination hp', Real.sqrt_one]
      have hz0 : z ≠ 0 := by
        intro h
        rw [h, norm_zero] at hnorm
        exact zero_ne_one hnorm
      refine ⟨Complex.arg z, ?_⟩
      change (Real.sin (Complex.arg z), Real.cos (Complex.arg z)) = p
      rw [Complex.sin_arg, Complex.cos_arg hz0, hnorm, div_one, div_one]
  · -- Inside the circle.
    intro p₀ hr0 hr1
    have hρ0 : 0 < p₀.1 ^ 2 + p₀.2 ^ 2 := Real.sqrt_pos.1 hr0
    have hρ1 : p₀.1 ^ 2 + p₀.2 ^ 2 < 1 := by
      have h := hr1
      simp only [r] at h
      rwa [Real.sqrt_lt' one_pos, one_pow] at h
    have hDpos : ∀ t, 0 < denom p₀ t := fun t =>
      add_pos hρ0 (mul_pos (by linarith) (Real.exp_pos _))
    refine ⟨⟨curve p₀, curve_zero p₀, fun t _ => (hasDerivAt_curve p₀ (hDpos t)).hasDerivWithinAt⟩,
      ?_⟩
    intro γ hγ0 hγ
    have hγT : ∀ T, IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Icc 0 T) :=
      fun T => hγ.mono Icc_subset_Ici_self
    have hρ0' : 0 < (γ 0).1 ^ 2 + (γ 0).2 ^ 2 := by rw [hγ0]; exact hρ0
    have hform : ∀ t ∈ Ici (0 : ℝ),
        (γ t).1 ^ 2 + (γ t).2 ^ 2 = (p₀.1 ^ 2 + p₀.2 ^ 2) / denom p₀ t := by
      intro t ht
      have h := normSq_mul_denom_eq (hγT t) t ⟨ht, le_rfl⟩
      rw [hγ0] at h
      rw [eq_div_iff (hDpos t).ne']
      exact h
    have hmono : ∀ s t : ℝ, s < t → denom p₀ s < denom p₀ t := by
      intro s t hst
      have he : Real.exp (2 * s) < Real.exp (2 * t) := Real.exp_lt_exp.2 (by linarith)
      simp only [denom]
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht hst
      simp only [r]
      rw [hform t ht, hform s hs]
      exact Real.sqrt_lt_sqrt (div_nonneg hρ0.le (hDpos t).le)
        (div_lt_div_of_pos_left hρ0 (hDpos s) (hmono s t hst))
    · -- The radius tends to zero, hence so does the solution.
      have hD : Tendsto (denom p₀) atTop atTop := by
        have h1 : Tendsto (fun t : ℝ => Real.exp (2 * t)) atTop atTop :=
          Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)
        have h2 := (h1.const_mul_atTop (by linarith : (0 : ℝ) < 1 - (p₀.1 ^ 2 + p₀.2 ^ 2)))
        exact tendsto_atTop_add_const_left _ _ h2
      have hρlim : Tendsto (fun t => (p₀.1 ^ 2 + p₀.2 ^ 2) / denom p₀ t) atTop (𝓝 0) :=
        hD.const_div_atTop _
      have hsqrt : Tendsto (fun t => Real.sqrt ((p₀.1 ^ 2 + p₀.2 ^ 2) / denom p₀ t)) atTop
          (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hρlim
        rw [Real.sqrt_zero] at h
        exact h
      refine squeeze_zero_norm' ?_ hsqrt
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [← hform t ht, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith)
      · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith)
    · refine ⟨Complex.arg ⟨p₀.1, p₀.2⟩, fun t ht => ?_⟩
      have h := eq_polar (hγT t) hρ0' t ⟨ht, le_rfl⟩
      rw [hγ0] at h
      exact h
  · -- Outside the circle.
    intro p₀ hr1
    have hρ1 : 1 < p₀.1 ^ 2 + p₀.2 ^ 2 := by
      have h := hr1
      simp only [r] at h
      rwa [Real.lt_sqrt zero_le_one, one_pow] at h
    have hanti : ∀ s t : ℝ, s < t → denom p₀ t < denom p₀ s := by
      intro s t hst
      have he : Real.exp (2 * s) < Real.exp (2 * t) := Real.exp_lt_exp.2 (by linarith)
      simp only [denom]
      nlinarith
    refine ⟨?_, ?_⟩
    · intro T γ hγ0 hγ
      have hρ0' : 0 < (γ 0).1 ^ 2 + (γ 0).2 ^ 2 := by rw [hγ0]; linarith
      have hD : ∀ t ∈ Icc 0 T, 0 < denom p₀ t := by
        intro t ht
        have h := denom_pos hγ hρ0' t ht
        rwa [hγ0] at h
      have hform : ∀ t ∈ Icc 0 T,
          (γ t).1 ^ 2 + (γ t).2 ^ 2 = (p₀.1 ^ 2 + p₀.2 ^ 2) / denom p₀ t := by
        intro t ht
        have h := normSq_mul_denom_eq hγ t ht
        rw [hγ0] at h
        rw [eq_div_iff (hD t ht).ne']
        exact h
      refine ⟨?_, Complex.arg ⟨p₀.1, p₀.2⟩, fun t ht => ?_⟩
      · intro s hs t ht hst
        simp only [r]
        rw [hform t ht, hform s hs]
        exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) (hD s hs).le)
          (div_lt_div_of_pos_left (by linarith) (hD t ht) (hanti s t hst))
      · have h := eq_polar hγ hρ0' t ht
        rw [hγ0] at h
        exact h
    · -- The radius is unbounded along solutions from `p₀`.
      intro M
      set ρ₀ : ℝ := p₀.1 ^ 2 + p₀.2 ^ 2 with hρ₀
      set M' : ℝ := |M| + 1 with hM'
      have hM'pos : 0 < M' := by positivity
      set δ : ℝ := min (1 / 2) (ρ₀ / (2 * M' ^ 2)) with hδ
      have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ2 : δ ≤ ρ₀ / (2 * M' ^ 2) := min_le_right _ _
      have hratio : 1 < (ρ₀ - δ) / (ρ₀ - 1) := by
        rw [one_lt_div (by linarith)]
        linarith
      set T : ℝ := Real.log ((ρ₀ - δ) / (ρ₀ - 1)) / 2 with hT
      have hT0 : 0 ≤ T := by
        have := Real.log_pos hratio
        positivity
      have hexpT : Real.exp (2 * T) = (ρ₀ - δ) / (ρ₀ - 1) := by
        rw [hT, mul_div_cancel₀ _ (two_ne_zero), Real.exp_log (by linarith)]
      have hDT : denom p₀ T = δ := by
        simp only [denom, ← hρ₀, hexpT]
        field_simp [(by linarith : ρ₀ - 1 ≠ 0)]
        ring
      have hDpos : ∀ t ∈ Icc 0 T, 0 < denom p₀ t := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with h | h
        · rw [h, hDT]
          exact hδpos
        · exact hδpos.trans (hDT ▸ hanti t T h)
      refine ⟨T, hT0, curve p₀, curve_zero p₀,
        fun t ht => (hasDerivAt_curve p₀ (hDpos t ht)).hasDerivWithinAt, ?_⟩
      simp only [r]
      rw [curve_normSq p₀ (hDpos T ⟨hT0, le_rfl⟩), hDT]
      have hbig : M' ^ 2 < ρ₀ / δ := by
        rw [lt_div_iff₀ hδpos]
        have : δ * (2 * M' ^ 2) ≤ ρ₀ := by
          rw [le_div_iff₀ (by positivity)] at hδ2
          linarith
        nlinarith
      calc M ≤ |M| := le_abs_self M
        _ < M' := by linarith
        _ = Real.sqrt (M' ^ 2) := (Real.sqrt_sq hM'pos.le).symm
        _ < Real.sqrt (ρ₀ / δ) := Real.sqrt_lt_sqrt (by positivity) hbig

end WantedExt.Dynamics.RadialDriftUnitCircle

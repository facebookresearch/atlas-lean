/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Paleoclimate, ice caps and radiative scattering

Formal target statements for two results behind ice-age climate theory:

1. **North's small ice-cap instability** (North 1984) in the diffusive Budyko–Sellers
   energy-balance model with a step ice albedo.
2. **Milankovitch–Berger insolation theorem** (Milankovitch 1941; Berger 1978): annual
   mean insolation, equal energy over equal arcs of true longitude, and caloric
   half-years on a Keplerian orbit.
-/

set_option autoImplicit false

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.PaleoclimateIceCapsRadiativeScatteringWanted

noncomputable section

/-! ## North small ice-cap instability -/

-- Step co-albedo with ice edge $x_s$: $a(x; x_s) = a_0$ for $x < x_s$ and $a(x; x_s) = a_1$ for
-- $x \ge x_s$.
private def northCoalbedo (a0 a1 xs x : ℝ) : ℝ := if x < xs then a0 else a1

-- Response $w$ to a source $q$ of the operator $B - \frac{d}{dx} D (1 - x^2) \frac{d}{dx}$ on
-- $[0, 1)$: $w$ is $C^1$ on $[0, 1)$, $w'(0) = 0$, $w$ is bounded, and
-- $-(D (1 - x^2) w')' + B w = q$ at every $x \in (0, 1)$ other than the jump point $x_s$.
private def IsNorthGreenResponse (D B : ℝ) (src : ℝ → ℝ) (xs : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 w (Ico 0 1) ∧
  derivWithin w (Ico 0 1) 0 = 0 ∧
  (∃ C : ℝ, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, x ≠ xs →
    -deriv (fun y => D * (1 - y ^ 2) * deriv w y) x + B * w x = src x)

/-- **North small ice-cap instability.**
Let $B, D > 0$, $0 < a_1 < a_0$, and let $A, T_s \in \mathbb{R}$ with $T_s + A/B > 0$. Let $S$
be $C^\infty$, positive on $[0, 1]$, with $\int_0^1 S(x)\, dx = 1$. For $x_s \in \mathbb{R}$ let
$a(x; x_s) = a_0$ for $x < x_s$ and $a(x; x_s) = a_1$ for $x \ge x_s$. For a function $q$ and a
point $x_s$, call $w$ a response to $q$ with jump at $x_s$ if $w$ is $C^1$ on $[0, 1)$, its
one-sided derivative at $0$ within $[0, 1)$ is $0$, $w$ is bounded on $[0, 1)$, and
$-(D (1 - x^2) w'(x))' + B w(x) = q(x)$ at every $x \in (0, 1)$ with $x \ne x_s$. Let $Q$ be a
function with $Q(x_s) = (T_s + A/B) / w(x_s)$ for every $x_s \in (0, 1)$ and every response $w$
to $S\, a(\cdot; x_s)$ with jump at $x_s$. Then:
1. For each $x_s \in (0, 1)$ there is a response $w$ to $S\, a(\cdot; x_s)$ with jump at $x_s$
   such that $w(x_s) > 0$ and every such response equals $w$ on $[0, 1)$.
2. There is $x_c \in (0, 1)$ such that $Q$ is strictly decreasing on $(x_c, 1)$.
3. There is $Q_1$ such that $Q(x_s) \to Q_1$ as $x_s \to 1^-$, and
   $(T_s + A/B) / w_{\mathrm{free}}(x) \to Q_1$ as $x \to 1^-$ for every response
   $w_{\mathrm{free}}$ to $a_0 S$ with jump at $1$. If moreover $Q'(x) > 0$ for some
   $x \in (0, 1)$, then $Q$ has a local maximum point $x_c \in (0, 1)$ such that $Q$ has no
   local maximum point in $(x_c, 1)$, $Q$ is strictly decreasing on $(x_c, 1)$, and
   $Q_1 < Q(x_c)$.

Sources:
- G. R. North, The small ice cap instability in diffusive climate models, *Journal of the
  Atmospheric Sciences* 41 (1984), no. 23, pp. 3390-3395,
  https://doi.org/10.1175/1520-0469(1984)041<3390:tsicii>2.0.co;2, at the sections that solve the
  model through the influence function of a point heat sink, for item 1; the abstract's statement
  that ice caps smaller than a critical size are unstable, for item 2; and the discussion of the
  resulting jumps between ice-free and finite-cap states, for item 3. The cited source states the
  hysteresis jump between equilibrium branches rather than this explicit limit/local-maximum
  formulation (not read; unverified). -/
public theorem_wanted north_small_ice_cap_instability
    (A B D Ts a0 a1 : ℝ) (S Q : ℝ → ℝ)
    (hB : 0 < B) (hD : 0 < D) (ha1 : 0 < a1) (ha10 : a1 < a0) (hTA : 0 < Ts + A / B)
    (hS : ∀ n : ℕ, ContDiff ℝ n S) (hSpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < S x)
    (hSnorm : ∫ x in (0 : ℝ)..1, S x = 1)
    (hQ : ∀ xs ∈ Ioo (0 : ℝ) 1, ∀ w : ℝ → ℝ,
      IsNorthGreenResponse D B (fun x => S x * northCoalbedo a0 a1 xs x) xs w →
      Q xs = (Ts + A / B) / w xs) :
    (∀ xs ∈ Ioo (0 : ℝ) 1, ∃ w : ℝ → ℝ,
      IsNorthGreenResponse D B (fun x => S x * northCoalbedo a0 a1 xs x) xs w ∧
      0 < w xs ∧
      ∀ w' : ℝ → ℝ,
        IsNorthGreenResponse D B (fun x => S x * northCoalbedo a0 a1 xs x) xs w' →
        EqOn w w' (Ico 0 1)) ∧
    (∃ xc ∈ Ioo (0 : ℝ) 1, StrictAntiOn Q (Ioo xc 1)) ∧
    (∃ Q1 : ℝ,
      Tendsto Q (nhdsWithin 1 (Iio 1)) (nhds Q1) ∧
      (∀ wfree : ℝ → ℝ, IsNorthGreenResponse D B (fun x => a0 * S x) 1 wfree →
        Tendsto (fun x => (Ts + A / B) / wfree x) (nhdsWithin 1 (Iio 1)) (nhds Q1)) ∧
      ((∃ x ∈ Ioo (0 : ℝ) 1, 0 < deriv Q x) →
        ∃ xc ∈ Ioo (0 : ℝ) 1, IsLocalMax Q xc ∧
          (∀ y ∈ Ioo xc 1, ¬ IsLocalMax Q y) ∧
          StrictAntiOn Q (Ioo xc 1) ∧
          Q1 < Q xc))

/-! ## Milankovitch–Berger insolation -/

-- Keplerian star–planet distance at true longitude $\lambda$,
-- $r = a (1 - e^2) / (1 + e \cos(\lambda - \varpi))$.
private def mbDistance (a e varpi lon : ℝ) : ℝ :=
  a * (1 - e ^ 2) / (1 + e * Real.cos (lon - varpi))

-- Solar declination $\delta$ with $\sin \delta = \sin \varepsilon \sin \lambda$.
private def mbDeclination (eps lon : ℝ) : ℝ :=
  Real.arcsin (Real.sin eps * Real.sin lon)

-- Sunset hour angle $h_0 \in [0, \pi]$ with $\cos h_0 = -\tan \varphi \tan \delta$, the cosine
-- clipped to $[-1, 1]$.
private def mbSunsetHourAngle (phi δ : ℝ) : ℝ :=
  Real.arccos (max (-1) (min 1 (-(Real.tan phi * Real.tan δ))))

-- Daily insolation geometry factor
-- $\Psi(\varphi, \lambda) = h_0 \sin \varphi \sin \delta + \cos \varphi \cos \delta \sin h_0$.
private def mbPsi (eps phi lon : ℝ) : ℝ :=
  mbSunsetHourAngle phi (mbDeclination eps lon) * Real.sin phi *
      Real.sin (mbDeclination eps lon) +
    Real.cos phi * Real.cos (mbDeclination eps lon) *
      Real.sin (mbSunsetHourAngle phi (mbDeclination eps lon))

-- Daily-mean insolation
-- $Q_{\mathrm{day}}(\varphi, \lambda) = (S_0 / \pi) (a / r)^2 \Psi(\varphi, \lambda)$.
private def mbDailyInsolation (S0 a e varpi eps phi lon : ℝ) : ℝ :=
  S0 / Real.pi * (a / mbDistance a e varpi lon) ^ 2 * mbPsi eps phi lon

-- Kepler's second law for the true longitude:
-- $d\lambda/dt = 2\pi a^2 \sqrt{1 - e^2} / (T_{\mathrm{yr}} r^2)$.
private def IsKeplerLongitude (a e varpi Tyr : ℝ) (lon : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt lon
    (2 * Real.pi * a ^ 2 * Real.sqrt (1 - e ^ 2) /
      (Tyr * mbDistance a e varpi (lon t) ^ 2)) t

/-- **Milankovitch–Berger insolation theorem.**
Let $R, a, T_{\mathrm{yr}}, S_0 > 0$, $0 \le e < 1$, $0 \le \varepsilon < \pi/2$ and
$\varpi \in \mathbb{R}$. Let $r(\lambda) = a (1 - e^2) / (1 + e \cos(\lambda - \varpi))$ and
$\delta(\lambda) = \arcsin(\sin \varepsilon \sin \lambda)$; let $h_0(\varphi, \delta) = \arccos c$,
where $c$ is $-\tan \varphi \tan \delta$ clipped to $[-1, 1]$; let
$\Psi(\varphi, \lambda) = h_0 \sin \varphi \sin \delta + \cos \varphi \cos \delta \sin h_0$ with
$\delta = \delta(\lambda)$ and $h_0 = h_0(\varphi, \delta(\lambda))$; and let
$Q_{\mathrm{day}}(\varphi, \lambda) = (S_0 / \pi) (a / r(\lambda))^2 \Psi(\varphi, \lambda)$.
Let $\lambda : \mathbb{R} \to \mathbb{R}$ be differentiable with
$\lambda'(t) = 2\pi a^2 \sqrt{1 - e^2} / (T_{\mathrm{yr}}\, r(\lambda(t))^2)$ for every $t$.
Then, for every $\varphi \in (-\pi/2, \pi/2)$ in items 1, 4 and 5:
1. For every $t_0$, the mean of $Q_{\mathrm{day}}(\varphi, \lambda(t))$ over
   $t \in [t_0, t_0 + T_{\mathrm{yr}}]$ is
   $S_0 / (2\pi^2 \sqrt{1 - e^2}) \int_0^{2\pi} \Psi(\varphi, \lambda)\, d\lambda$.
2. For all $t_1, t_2$, $\int_{t_1}^{t_2} \pi R^2 S_0 (a / r(\lambda(t)))^2\, dt$ equals
   $\pi R^2 S_0 T_{\mathrm{yr}} / (2\pi \sqrt{1 - e^2})\, (\lambda(t_2) - \lambda(t_1))$.
3. If $\lambda(t_0) = 0$, $\lambda(t_1) = \pi$ and $\lambda(t_2) = 2\pi$, then
   $t_1 - t_0 = t_2 - t_1$ iff $e \sin \varpi = 0$.
4. If $\lambda(t_0) = 0$ and $\lambda(t_1) = \pi$, then
   $\int_{t_0}^{t_1} Q_{\mathrm{day}}(\varphi, \lambda(t))\, dt$ equals
   $S_0 T_{\mathrm{yr}} / (2\pi^2 \sqrt{1 - e^2}) \int_0^\pi \Psi(\varphi, \lambda)\, d\lambda$.
5. $\Psi(\varphi, \lambda + \pi) = \Psi(-\varphi, \lambda)$ for every $\lambda$, and
   $\int_0^\pi \Psi(\varphi, \lambda)\, d\lambda$ equals
   $\int_\pi^{2\pi} \Psi(-\varphi, \lambda)\, d\lambda$.

Sources:
- M. Milankovitch, *Kanon der Erdbestrahlung und seine Anwendung auf das Eiszeitenproblem*,
  Königlich Serbische Akademie, Special Publications 133, Belgrade, 1941, at the chapter on the
  annual insolation, for item 1, and the chapter on the caloric half-years, for items 2-5 (not
  read; unverified).
- A. L. Berger, Long-term variations of daily insolation and Quaternary climatic changes, *Journal
  of the Atmospheric Sciences* 35 (1978), no. 12, pp. 2362-2367,
  https://doi.org/10.1175/1520-0469(1978)035<2362:ltvodi>2.0.co;2, at the second part of the note,
  on the computation of daily insolation, for the daily-insolation formula in the preamble (not
  read; unverified). -/
public theorem_wanted milankovitch_berger_planetary_insolation
    (R a e Tyr S0 eps varpi : ℝ) (lon : ℝ → ℝ)
    (hR : 0 < R) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (hT : 0 < Tyr)
    (hS0 : 0 < S0) (heps0 : 0 ≤ eps) (heps1 : eps < Real.pi / 2)
    (hlon : IsKeplerLongitude a e varpi Tyr lon) :
    (∀ phi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ t0 : ℝ,
      1 / Tyr * ∫ t in t0..(t0 + Tyr), mbDailyInsolation S0 a e varpi eps phi (lon t) =
        S0 / (2 * Real.pi ^ 2 * Real.sqrt (1 - e ^ 2)) *
          ∫ l in (0 : ℝ)..(2 * Real.pi), mbPsi eps phi l) ∧
    (∀ t1 t2 : ℝ,
      ∫ t in t1..t2, Real.pi * R ^ 2 * S0 * (a / mbDistance a e varpi (lon t)) ^ 2 =
        Real.pi * R ^ 2 * S0 * Tyr / (2 * Real.pi * Real.sqrt (1 - e ^ 2)) *
          (lon t2 - lon t1)) ∧
    (∀ t0 t1 t2 : ℝ, lon t0 = 0 → lon t1 = Real.pi → lon t2 = 2 * Real.pi →
      (t1 - t0 = t2 - t1 ↔ e * Real.sin varpi = 0)) ∧
    (∀ phi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ t0 t1 : ℝ,
      lon t0 = 0 → lon t1 = Real.pi →
      ∫ t in t0..t1, mbDailyInsolation S0 a e varpi eps phi (lon t) =
        S0 * Tyr / (2 * Real.pi ^ 2 * Real.sqrt (1 - e ^ 2)) *
          ∫ l in (0 : ℝ)..Real.pi, mbPsi eps phi l) ∧
    (∀ phi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ l : ℝ,
      mbPsi eps phi (l + Real.pi) = mbPsi eps (-phi) l) ∧
    (∀ phi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∫ l in (0 : ℝ)..Real.pi, mbPsi eps phi l =
        ∫ l in Real.pi..(2 * Real.pi), mbPsi eps (-phi) l)

end

end WantedExt.EarthScience.PaleoclimateIceCapsRadiativeScatteringWanted

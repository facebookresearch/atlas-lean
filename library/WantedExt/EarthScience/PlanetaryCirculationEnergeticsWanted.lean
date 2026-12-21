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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Planetary circulation energetics and regimes

Formal target statements for five results on global constraints of planetary
atmospheric circulations:

1. **Hide's non-superrotation theorem** (Hide 1969): maximum principle for absolute
   angular momentum in steady axisymmetric viscous flow.
2. **Lorenz available potential energy** (Lorenz 1955): isentropic-coordinate form of
   the total potential energy and the variational characterization of the reference
   state.
3. **Emanuel maximum potential intensity** (Emanuel 1986; Bister and Emanuel 1998).
4. **Charney–DeVore multiple blocking equilibria** (Charney and DeVore 1979).
5. **Plumb two-wave instability of the resting stratosphere** (Holton and Lindzen 1972;
   Plumb 1977).
-/

set_option autoImplicit false

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.PlanetaryCirculationEnergeticsWanted

noncomputable section

/-! ## Hide's non-superrotation theorem -/

-- Absolute angular momentum per unit mass $M(s, z) = s (\Omega s + u(s, z))$ on the meridional
-- half-plane, with $s$ the distance from the rotation axis and $z$ the height.
private def hideM (Ω : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * (Ω * p.1 + u p)

-- Radial partial derivative $\partial_s g(s, z)$.
private def dS (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => g (s, p.2)) p.1

-- Vertical partial derivative $\partial_z g(s, z)$.
private def dZ (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun z => g (p.1, z)) p.2

-- Second radial partial derivative $\partial_s^2 g(s, z)$.
private def dSS (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s => deriv (fun s' => g (s', p.2)) s) p.1

-- Second vertical partial derivative $\partial_z^2 g(s, z)$.
private def dZZ (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun z => deriv (fun z' => g (p.1, z')) z) p.2

-- Mixed partial derivative $\partial_z \partial_s g(s, z)$.
private def dSZ (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun z => deriv (fun s => g (s, z)) p.1) p.2

-- Axisymmetric viscous operator $\partial_s^2 M - s^{-1} \partial_s M + \partial_z^2 M$.
private def hideViscousOp (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dSS g p - dS g p / p.1 + dZZ g p

/-- **Hide's non-superrotation theorem.**
Let $\nu, \Omega, a > 0$ and let $D$ be a nonempty connected open subset of
$\{(s, z) \in \mathbb{R}^2 : s > 0\}$. Let $u, \mathcal{S} : \mathbb{R}^2 \to \mathbb{R}$ and
$v = (v_s, v_z) : \mathbb{R}^2 \to \mathbb{R}^2$, with $v$ locally bounded on $D$. Let
$M(s, z) = s (\Omega s + u(s, z))$ be $C^2$ on $D$ and continuous on $\overline{D}$, let
$\mathcal{V} M = \partial_s^2 M - s^{-1} \partial_s M + \partial_z^2 M$, and assume
$v_s \partial_s M + v_z \partial_z M = \nu\, \mathcal{V} M + \mathcal{S}$ on $D$. Then:
1. If $\mathcal{S} = 0$ on $D$: no point of $D$ is a strict local maximum point of $M$; $M$ is
   constant on a neighborhood of every local maximum point of $M$ in $D$; and for every
   bounded nonempty open $D' \subseteq D$ there is a point $q$ of the boundary of $D'$ with
   $M \le M(q)$ on $\overline{D'}$.
2. If $p \in D$ is a strict local maximum point of $M$ with $\partial_s^2 M(p) < 0$ and
   $\partial_s^2 M(p)\, \partial_z^2 M(p) - (\partial_z \partial_s M(p))^2 > 0$, then
   $\mathcal{S}(p) > 0$.
3. If $\mathcal{S} = 0$ on $D$, $D$ is bounded and $M \le \Omega a^2$ on the boundary of $D$,
   then either $M < \Omega a^2$ on $D$ or $M$ is constant on $D$; and
   $u(s, z) \le \Omega (a^2 - s^2) / s < 0$ at every $(s, z) \in D$ with $s > a$.

Sources:
- R. Hide, Dynamics of the atmospheres of the major planets with an appendix on the viscous boundary
  layer at the rigid bounding surface of an electrically-conducting rotating fluid in the presence
  of a magnetic field, *Journal of the Atmospheric Sciences* 26 (1969), no. 5, pp. 841-853,
  https://doi.org/10.1175/1520-0469(1969)026<0841:dotaot>2.0.co;2, at the section of the main text
  (not the appendix) on the angular-momentum theorem for axisymmetric viscous flow, for items 1-3
  (not read; unverified). -/
public theorem_wanted hide_non_superrotation_theorem
    (ν Ω a : ℝ) (D : Set (ℝ × ℝ)) (u S : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ)
    (hν : 0 < ν) (hΩ : 0 < Ω) (ha : 0 < a)
    (hDo : IsOpen D) (hDc : IsConnected D) (hDs : ∀ p ∈ D, 0 < p.1)
    (hv : ∀ p ∈ D, ∃ U ∈ nhds p, ∃ C : ℝ, ∀ q ∈ U ∩ D, ‖v q‖ ≤ C)
    (hM2 : ContDiffOn ℝ 2 (hideM Ω u) D)
    (hMc : ContinuousOn (hideM Ω u) (closure D))
    (hbal : ∀ p ∈ D,
      (v p).1 * dS (hideM Ω u) p + (v p).2 * dZ (hideM Ω u) p =
        ν * hideViscousOp (hideM Ω u) p + S p) :
    ((∀ p ∈ D, S p = 0) →
      (∀ p ∈ D, ¬ ∃ U ∈ nhds p, ∀ q ∈ U, q ≠ p → hideM Ω u q < hideM Ω u p) ∧
      (∀ p ∈ D, IsLocalMax (hideM Ω u) p →
        ∃ U ∈ nhds p, ∀ q ∈ U, hideM Ω u q = hideM Ω u p) ∧
      (∀ D' : Set (ℝ × ℝ), IsOpen D' → D' ⊆ D → Bornology.IsBounded D' → D'.Nonempty →
        ∃ q ∈ frontier D', ∀ x ∈ closure D', hideM Ω u x ≤ hideM Ω u q)) ∧
    (∀ p ∈ D, (∃ U ∈ nhds p, ∀ q ∈ U, q ≠ p → hideM Ω u q < hideM Ω u p) →
      dSS (hideM Ω u) p < 0 →
      0 < dSS (hideM Ω u) p * dZZ (hideM Ω u) p - dSZ (hideM Ω u) p ^ 2 →
      0 < S p) ∧
    ((∀ p ∈ D, S p = 0) → Bornology.IsBounded D →
      (∀ q ∈ frontier D, hideM Ω u q ≤ Ω * a ^ 2) →
      ((∀ p ∈ D, hideM Ω u p < Ω * a ^ 2) ∨ ∃ C : ℝ, ∀ p ∈ D, hideM Ω u p = C) ∧
      (∀ p ∈ D, a < p.1 →
        u p ≤ Ω * (a ^ 2 - p.1 ^ 2) / p.1 ∧ Ω * (a ^ 2 - p.1 ^ 2) / p.1 < 0))

/-! ## Lorenz available potential energy -/

-- Isentropic mean pressure $\bar{p}(\theta) = \mu(X)^{-1} \int_X p(x, \theta)\, d\mu(x)$.
private def lorenzMeanPressure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ → ℝ) (θ : ℝ) : ℝ :=
  (μ univ).toReal⁻¹ * ∫ x, p x θ ∂μ

-- Total potential energy in isentropic coordinates,
-- $\Pi[p] = c_\Pi \int_X \int_0^\infty p(x, \theta)^{1+\kappa}\, d\theta\, d\mu(x)$ with
-- $c_\Pi = c_p / (g (1 + \kappa) p_0^\kappa)$.
private def lorenzTotalPE {X : Type*} [MeasurableSpace X] (cp g κ p0 : ℝ) (μ : Measure X)
    (p : X → ℝ → ℝ) : ℝ :=
  cp / (g * (1 + κ) * p0 ^ κ) * ∫ x, (∫ θ in Ioi (0 : ℝ), p x θ ^ (1 + κ)) ∂μ

/-- **Lorenz available potential energy.**
Let $c_p, g, \kappa, p_0 > 0$ and $c_\Pi = c_p / (g (1 + \kappa) p_0^\kappa)$.
1. (Column identity.) Let $p_s > 0$, let $\theta_c$ be continuous and strictly decreasing on
   $(0, p_s]$ with $\theta_c(p_s) > 0$, $\theta_c(p) \to \infty$ and
   $\theta_c(p)\, p^{1+\kappa} \to 0$ as $p \to 0^+$, and let $p_c$ satisfy $p_c(\theta) = p_s$
   for $\theta \le \theta_c(p_s)$ and $p_c(\theta) \in (0, p_s]$ with
   $\theta_c(p_c(\theta)) = \theta$ for $\theta \ge \theta_c(p_s)$, with $p_c^{1+\kappa}$
   integrable on $(0, \infty)$. Then
   $(c_p / g) \int_0^{p_s} \theta_c(p)\, (p / p_0)^\kappa\, dp$ equals
   $c_\Pi \int_0^\infty p_c(\theta)^{1+\kappa}\, d\theta$.
2. (Variational characterization.) Let $(X, \mu)$ be a finite measure space with
   $\mu(X) \ne 0$. For $p : X \times \mathbb{R} \to \mathbb{R}$ let
   $\bar{p}(\theta) = \mu(X)^{-1} \int_X p(x, \theta)\, d\mu(x)$ and
   $\Pi[p] = c_\Pi \int_X \int_0^\infty p(x, \theta)^{1+\kappa}\, d\theta\, d\mu(x)$, and let
   $\Pi[\bar{p}]$ be $\Pi$ of the field $(x, \theta) \mapsto \bar{p}(\theta)$. Let $p \ge 0$ be
   jointly measurable and nonincreasing in $\theta$ for each $x$, with $p^{1+\kappa}$ integrable
   on $X \times (0, \infty)$ and $p(\cdot, \theta)$ $\mu$-integrable for every $\theta$. Then
   $\Pi[\bar{p}] \le \Pi[p]$;
   $\Pi[p] - \Pi[\bar{p}]$ equals
   $c_\Pi \int_0^\infty \int_X (p^{1+\kappa} - \bar{p}^{1+\kappa})\, d\mu\, d\theta$;
   and $\Pi[p] = \Pi[\bar{p}]$ iff, for almost every $\theta > 0$,
   $p(x, \theta) = \bar{p}(\theta)$ for $\mu$-almost every $x$.

Sources:
- E. N. Lorenz, Available potential energy and the maintenance of the general circulation, *Tellus*
  7 (1955), no. 2, pp. 157-167, https://doi.org/10.1111/j.2153-3490.1955.tb01148.x, at the section
  that expresses the total potential energy in isentropic coordinates, for item 1, and the abstract
  and the sections that define available potential energy as the excess over the minimum reached
  by adiabatic rearrangement, for item 2 (not read; unverified). -/
public theorem_wanted lorenz_available_potential_energy
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (cp g κ p0 : ℝ) (hcp : 0 < cp) (hg : 0 < g) (hκ : 0 < κ) (hp0 : 0 < p0) :
    (∀ (ps : ℝ) (θcol pcol : ℝ → ℝ), 0 < ps →
      StrictAntiOn θcol (Ioc 0 ps) → ContinuousOn θcol (Ioc 0 ps) → 0 < θcol ps →
      Tendsto θcol (nhdsWithin 0 (Ioi 0)) atTop →
      Tendsto (fun q => θcol q * q ^ (1 + κ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) →
      (∀ θ : ℝ, θ ≤ θcol ps → pcol θ = ps) →
      (∀ θ : ℝ, θcol ps ≤ θ → pcol θ ∈ Ioc 0 ps ∧ θcol (pcol θ) = θ) →
      IntegrableOn (fun θ => pcol θ ^ (1 + κ)) (Ioi 0) →
      cp / g * ∫ q in (0 : ℝ)..ps, θcol q * (q / p0) ^ κ =
        cp / (g * (1 + κ) * p0 ^ κ) * ∫ θ in Ioi (0 : ℝ), pcol θ ^ (1 + κ)) ∧
    (∀ p : X → ℝ → ℝ, μ univ ≠ 0 →
      (∀ x θ, 0 ≤ p x θ) → (∀ x, Antitone (p x)) →
      Measurable (fun q : X × ℝ => p q.1 q.2) →
      Integrable (fun q : X × ℝ => p q.1 q.2 ^ (1 + κ)) (μ.prod (volume.restrict (Ioi 0))) →
      (∀ θ, Integrable (fun x => p x θ) μ) →
      lorenzTotalPE cp g κ p0 μ (fun _ θ => lorenzMeanPressure μ p θ) ≤
        lorenzTotalPE cp g κ p0 μ p ∧
      lorenzTotalPE cp g κ p0 μ p -
          lorenzTotalPE cp g κ p0 μ (fun _ θ => lorenzMeanPressure μ p θ) =
        cp / (g * (1 + κ) * p0 ^ κ) *
          ∫ θ in Ioi (0 : ℝ),
            (∫ x, (p x θ ^ (1 + κ) - lorenzMeanPressure μ p θ ^ (1 + κ)) ∂μ) ∧
      (lorenzTotalPE cp g κ p0 μ p =
          lorenzTotalPE cp g κ p0 μ (fun _ θ => lorenzMeanPressure μ p θ) ↔
        ∀ᵐ θ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ x ∂μ,
          p x θ = lorenzMeanPressure μ p θ))

/-! ## Emanuel maximum potential intensity -/

/-- **Emanuel maximum potential intensity of tropical cyclones.**
Let $C_k, C_D, r_m, v_m > 0$, $0 < T_o < T_s$ and $s_0^*, k_0^*, k_b \in \mathbb{R}$, and let
$M = r_m v_m$. Let $s^*, s_b : \mathbb{R} \to \mathbb{R}$ with $s_b = s^*$, differentiable at
$M$, and assume $M / r_m^2 = -(T_s - T_o)\, s^{*\prime}(M)$ and
$T_s (s_0^* - s_b(M)) = k_0^* - k_b$. Then:
1. If $s_b'(M) = -C_k (s_0^* - s_b(M)) / (C_D r_m v_m)$, then
   $v_m^2 = (C_k / C_D)(T_s - T_o)(s_0^* - s_b(M))$ and
   $v_m^2 = (C_k / C_D)((T_s - T_o) / T_s)(k_0^* - k_b)$.
2. (Bister–Emanuel.) If
   $s_b'(M) = -(C_k (s_0^* - s_b(M)) + C_D v_m^2 / T_s) / (C_D r_m v_m)$, then
   $v_m^2 = (C_k / C_D)((T_s - T_o) / T_o)(k_0^* - k_b)$.

Sources:
- K. A. Emanuel, An air–sea interaction theory for tropical cyclones. Part I: Steady-state
  maintenance, *Journal of the Atmospheric Sciences* 43 (1986), no. 6, pp. 585-605,
  https://doi.org/10.1175/1520-0469(1986)043<0585:aasitf>2.0.co;2, at the section that derives the
  maximum wind of the steady model from the boundary-layer and free-tropospheric balances, for the
  balances of the preamble (the free-tropospheric relation between $M / r_m^2$ and
  $s^{*\prime}(M)$, the matching $s_b = s^*$ of boundary-layer and saturation entropy, and the
  surface relation between the entropy and enthalpy deficits) and for item 1, whose hypothesis is
  the boundary-layer balance of surface entropy flux against surface friction (not read;
  unverified).
- M. Bister and K. A. Emanuel, Dissipative heating and hurricane intensity, *Meteorology and
  Atmospheric Physics* 65 (1998), no. 3-4, pp. 233-240, https://doi.org/10.1007/bf01030791, at the
  section that adds dissipative heating to the potential-intensity derivation, for item 2, whose
  hypothesis adds the frictional heating $C_D v_m^2 / T_s$ to that balance (not read;
  unverified). -/
public theorem_wanted emanuel_hurricane_maximum_potential_intensity
    (Ck CD Ts To rm vm s0 k0 kb dsStar dsB : ℝ) (sStar sB : ℝ → ℝ)
    (hCk : 0 < Ck) (hCD : 0 < CD) (hTo : 0 < To) (hToTs : To < Ts)
    (hrm : 0 < rm) (hvm : 0 < vm)
    (hmix : ∀ M : ℝ, sB M = sStar M)
    (hdsStar : HasDerivAt sStar dsStar (rm * vm))
    (hdsB : HasDerivAt sB dsB (rm * vm))
    (hfree : rm * vm / rm ^ 2 = -(Ts - To) * dsStar)
    (henth : Ts * (s0 - sB (rm * vm)) = k0 - kb) :
    (dsB = -(Ck * (s0 - sB (rm * vm))) / (CD * rm * vm) →
      vm ^ 2 = Ck / CD * (Ts - To) * (s0 - sB (rm * vm)) ∧
      vm ^ 2 = Ck / CD * ((Ts - To) / Ts) * (k0 - kb)) ∧
    (dsB = -(Ck * (s0 - sB (rm * vm)) + CD * vm ^ 2 / Ts) / (CD * rm * vm) →
      vm ^ 2 = Ck / CD * ((Ts - To) / To) * (k0 - kb))

/-! ## Charney–DeVore multiple equilibria -/

-- Charney–DeVore steady-state cubic
-- $F(U) = (U^* - U)(\kappa^2 + k^2 (U - U_R)^2) - \gamma h_0^2 U$.
private def cdvCubic (Ustar UR κ k γ h0 U : ℝ) : ℝ :=
  (Ustar - U) * (κ ^ 2 + k ^ 2 * (U - UR) ^ 2) - γ * h0 ^ 2 * U

-- Three-mode truncation vector field: $\dot{U} = \kappa (U^* - U) + c h_0 B$,
-- $\dot{A} = -\kappa A + k (U - U_R) B$, $\dot{B} = -\kappa B - k (U - U_R) A - d h_0 U$.
private def cdvVectorField (Ustar UR κ k h0 c d : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (κ * (Ustar - y.1) + c * h0 * y.2.2,
   -κ * y.2.1 + k * (y.1 - UR) * y.2.2,
   -κ * y.2.2 - k * (y.1 - UR) * y.2.1 - d * h0 * y.1)

-- Slaved zonal-flow field $G(U) = \kappa F(U) / (\kappa^2 + k^2 (U - U_R)^2)$.
private def cdvSlaved (Ustar UR κ k γ h0 U : ℝ) : ℝ :=
  κ * cdvCubic Ustar UR κ k γ h0 U / (κ ^ 2 + k ^ 2 * (U - UR) ^ 2)

-- Region of $(\kappa, h_0)$ with $\kappa, h_0 > 0$ in which $F$ has three distinct real roots.
private def cdvThreeRootRegion (Ustar UR k γ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ ∃ U1 U2 U3 : ℝ, U1 < U2 ∧ U2 < U3 ∧
    cdvCubic Ustar UR q.1 k γ q.2 U1 = 0 ∧ cdvCubic Ustar UR q.1 k γ q.2 U2 = 0 ∧
    cdvCubic Ustar UR q.1 k γ q.2 U3 = 0}

/-- **Charney–DeVore multiple blocking equilibria.**
Let $k, c, d > 0$, $0 < U_R < U^*$ and $\gamma = c d$. For $\kappa, h_0 \in \mathbb{R}$ let
$F(U) = (U^* - U)(\kappa^2 + k^2 (U - U_R)^2) - \gamma h_0^2 U$ and
$G(U) = \kappa F(U) / (\kappa^2 + k^2 (U - U_R)^2)$, and let $V(U, A, B)$ have components
$\kappa (U^* - U) + c h_0 B$, $-\kappa A + k (U - U_R) B$ and
$-\kappa B - k (U - U_R) A - d h_0 U$. Let $\mathcal{R}$ be the set of $(\kappa, h_0)$ with
$\kappa, h_0 > 0$ for which $F$ has three distinct real roots. Then:
1. For $\kappa > 0$ and every $h_0$ and $U$: $V(U, A, B) = 0$ for some $A, B$ iff $F(U) = 0$.
2. For every $\kappa > 0$ there is $h_1 > 0$ such that $F$ has exactly one real root whenever
   $|h_0| < h_1$; and for every $h_0$ there is $\kappa_1 > 0$ such that $F$ has exactly one
   real root whenever $\kappa > \kappa_1$.
3. For every $\varepsilon > 0$ there is $h_1 > 0$ such that for each $h_0 \in (0, h_1)$ there
   is $\kappa_0 > 0$ such that for each $\kappa \in (0, \kappa_0)$ the real roots of $F$ are
   exactly three numbers $U_1 < U_R < U_2 < U_3 < U^*$; $(U_R - U_1) / h_0$ and
   $(U_2 - U_R) / h_0$ are within $\varepsilon$ of $\sqrt{\gamma U_R / (k^2 (U^* - U_R))}$;
   $F'(U_1) < 0$, $F'(U_2) > 0$ and $F'(U_3) < 0$; and $G'(U_1) < 0$, $G'(U_2) > 0$ and
   $G'(U_3) < 0$.
4. At every boundary point $(\kappa, h_0)$ of $\mathcal{R}$ with $\kappa, h_0 > 0$, $F$ has a
   root $U$ with $F'(U) = 0$.

Sources:
- J. G. Charney and J. G. DeVore, Multiple flow equilibria in the atmosphere and blocking, *Journal
  of the Atmospheric Sciences* 36 (1979), no. 7, pp. 1205-1216,
  https://doi.org/10.1175/1520-0469(1979)036<1205:mfeita>2.0.co;2, at the abstract and the section
  on the highly truncated spectral barotropic channel model with topographic forcing: its
  equilibria as the roots of a cubic in the zonal wind, for item 1; the single equilibrium under
  weak topography or strong damping, for item 2; the three equilibria, blocked, intermediate and
  zonal, and their stability, for item 3; and the dependence of the number of equilibria on the
  forcing and damping, for item 4. The source does not prove the root asymptotics of item 3 or the
  double root of item 4 in the stated form (not read; unverified). -/
public theorem_wanted charney_devore_multiple_blocking_equilibria
    (Ustar UR k c d : ℝ) (hUR : 0 < UR) (hURU : UR < Ustar) (hk : 0 < k)
    (hc : 0 < c) (hd : 0 < d) :
    (∀ κ h0 U : ℝ, 0 < κ →
      ((∃ A B : ℝ, cdvVectorField Ustar UR κ k h0 c d (U, A, B) = 0) ↔
        cdvCubic Ustar UR κ k (c * d) h0 U = 0)) ∧
    (∀ κ : ℝ, 0 < κ → ∃ h1 > 0, ∀ h0 : ℝ, |h0| < h1 →
      ∃! U : ℝ, cdvCubic Ustar UR κ k (c * d) h0 U = 0) ∧
    (∀ h0 : ℝ, ∃ κ1 > 0, ∀ κ > κ1, ∃! U : ℝ, cdvCubic Ustar UR κ k (c * d) h0 U = 0) ∧
    (∀ ε > 0, ∃ h1 > 0, ∀ h0 ∈ Ioo 0 h1, ∃ κ0 > 0, ∀ κ ∈ Ioo 0 κ0,
      ∃ U1 U2 U3 : ℝ, U1 < UR ∧ UR < U2 ∧ U2 < U3 ∧ U3 < Ustar ∧
        (∀ U : ℝ, cdvCubic Ustar UR κ k (c * d) h0 U = 0 ↔ U = U1 ∨ U = U2 ∨ U = U3) ∧
        |(UR - U1) / h0 - Real.sqrt (c * d * UR / (k ^ 2 * (Ustar - UR)))| < ε ∧
        |(U2 - UR) / h0 - Real.sqrt (c * d * UR / (k ^ 2 * (Ustar - UR)))| < ε ∧
        deriv (cdvCubic Ustar UR κ k (c * d) h0) U1 < 0 ∧
        0 < deriv (cdvCubic Ustar UR κ k (c * d) h0) U2 ∧
        deriv (cdvCubic Ustar UR κ k (c * d) h0) U3 < 0 ∧
        deriv (cdvSlaved Ustar UR κ k (c * d) h0) U1 < 0 ∧
        0 < deriv (cdvSlaved Ustar UR κ k (c * d) h0) U2 ∧
        deriv (cdvSlaved Ustar UR κ k (c * d) h0) U3 < 0) ∧
    (∀ q ∈ frontier (cdvThreeRootRegion Ustar UR k (c * d)), 0 < q.1 → 0 < q.2 →
      ∃ U : ℝ, cdvCubic Ustar UR q.1 k (c * d) q.2 U = 0 ∧
        deriv (cdvCubic Ustar UR q.1 k (c * d) q.2) U = 0)

/-! ## Plumb two-wave QBO instability -/

-- Momentum flux of the wave with phase speed $\pm c$,
-- $F_\pm(z) = \pm F_0 \exp(-\int_0^z \alpha N / (k (c \mp \bar{u}(z'))^2)\, dz')$.
private def plumbFlux (sgn F0 α N k c : ℝ) (ubar : ℝ → ℝ) (z : ℝ) : ℝ :=
  sgn * F0 * Real.exp (-∫ z' in (0 : ℝ)..z, α * N / (k * (c - sgn * ubar z') ^ 2))

-- Wave drag on the mean flow, $-\rho_0^{-1} \partial_z (F_+ + F_-)$.
private def plumbWaveDrag (ρ0 F0 α N k c : ℝ) (ubar : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(1 / ρ0) *
    deriv (fun z' => plumbFlux 1 F0 α N k c ubar z' + plumbFlux (-1) F0 α N k c ubar z') z

-- Damping scale $\lambda = \alpha N / (k c^2)$.
private def plumbLambda (α N k c : ℝ) : ℝ := α * N / (k * c ^ 2)

-- Forcing strength $\mu = 4 \alpha N F_0 / (\rho_0 k c^3)$.
private def plumbMu (ρ0 F0 α N k c : ℝ) : ℝ := 4 * α * N * F0 / (ρ0 * k * c ^ 3)

-- Linearized mean-flow operator $\mathcal{L}_\mu w = \nu w'' + \mu (e^{-\lambda z} \int_0^z w)'$
-- on real profiles.
private def plumbLinearRHS (ν lam μ : ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  ν * deriv (deriv w) z +
    μ * deriv (fun z' => Real.exp (-lam * z') * ∫ y in (0 : ℝ)..z', w y) z

-- The same operator $\mathcal{L}_\mu$ on complex-valued profiles.
private def plumbLinearRHSC (ν lam μ : ℝ) (w : ℝ → ℂ) (z : ℝ) : ℂ :=
  (ν : ℂ) * deriv (deriv w) z +
    (μ : ℂ) * deriv (fun z' => (Real.exp (-lam * z') : ℂ) * ∫ y in (0 : ℝ)..z', w y) z

/-- **Plumb two-wave instability of the resting stratosphere.**
Let $\rho_0, \nu, D, k, c, F_0, \alpha, N > 0$. For $\bar{u} : \mathbb{R} \to \mathbb{R}$ let
$F_\pm(z) = \pm F_0 \exp(-\int_0^z \alpha N / (k (c \mp \bar{u}(z'))^2)\, dz')$ and
$\mathcal{D}[\bar{u}](z) = -\rho_0^{-1} \partial_z (F_+ + F_-)(z)$. Let
$\lambda = \alpha N / (k c^2)$ and $\mu_0 = 4 \alpha N F_0 / (\rho_0 k c^3)$, and for
$\mu \in \mathbb{R}$ and a real- or complex-valued $w$ on $\mathbb{R}$ let
$\mathcal{L}_\mu w(z) = \nu w''(z) + \mu\, \partial_z (e^{-\lambda z} \int_0^z w)$. Then:
1. $\mathcal{D}[0](z) = 0$ for every $z$.
2. For every $C^1$ function $u$ and $z \in (0, D)$, the map
   $\varepsilon \mapsto \mathcal{D}[\varepsilon u](z)$ has derivative
   $\mu_0\, \partial_z (e^{-\lambda z} \int_0^z u)$ at $\varepsilon = 0$.
3. For every $\mu$ with $0 < \mu < \sqrt{2} \pi \nu / D^2$ there are $C, \gamma > 0$ such that
   every $u(t, z)$ that is $C^2$ on $\mathbb{R}^2$, satisfies
   $\partial_t u(t, z) = \mathcal{L}_\mu u(t, \cdot)(z)$ for $t > 0$ and $0 < z < D$, and
   satisfies $u(t, 0) = u(t, D) = 0$ for $t \ge 0$, obeys
   $\int_0^D u(t, z)^2\, dz \le C e^{-\gamma t} \int_0^D u(0, z)^2\, dz$ for every $t \ge 0$.
4. There is $\mu_c$ such that for every $\mu > \mu_c$ there are $\sigma \in \mathbb{C}$ with
   $\operatorname{Re} \sigma > 0$ and a $C^2$ function $\varphi : \mathbb{R} \to \mathbb{C}$,
   nonzero at some point of $(0, D)$, with $\varphi(0) = \varphi(D) = 0$ and
   $\sigma \varphi(z) = \mathcal{L}_\mu \varphi(z)$ for every $z \in (0, D)$.

Sources:
- J. R. Holton and R. S. Lindzen, An updated theory for the quasi-biennial cycle of the tropical
  stratosphere, *Journal of the Atmospheric Sciences* 29 (1972), no. 6, pp. 1076-1080,
  https://doi.org/10.1175/1520-0469(1972)029<1076:autftq>2.0.co;2, at the abstract and the section
  that sets up the mean-flow equation forced by two thermally damped waves, for the fluxes $F_\pm$
  and the wave drag $\mathcal{D}$ of the preamble (not read; unverified).
- R. A. Plumb, The interaction of two internal waves with the mean flow: implications for the theory
  of the quasi-biennial oscillation, *Journal of the Atmospheric Sciences* 34 (1977), no. 12, pp.
  1847-1858, https://doi.org/10.1175/1520-0469(1977)034<1847:tiotiw>2.0.co;2, at the abstract and
  the section on the stability of the steady two-wave solution: the resting state as a steady
  solution, for item 1; the linearized mean-flow equation about it, for item 2; its stability
  below a critical forcing, for item 3; and its instability above that forcing, for item 4. The
  source does not state the energy-bound inequality explicitly (not read; unverified). -/
public theorem_wanted plumb_two_wave_qbo_reversal
    (ρ0 ν D k c F0 α N : ℝ) (hρ0 : 0 < ρ0) (hν : 0 < ν) (hD : 0 < D) (hk : 0 < k)
    (hc : 0 < c) (hF0 : 0 < F0) (hα : 0 < α) (hN : 0 < N) :
    (∀ z : ℝ, plumbWaveDrag ρ0 F0 α N k c (fun _ => 0) z = 0) ∧
    (∀ u : ℝ → ℝ, ContDiff ℝ 1 u → ∀ z ∈ Ioo 0 D,
      HasDerivAt (fun ε : ℝ => plumbWaveDrag ρ0 F0 α N k c (fun z' => ε * u z') z)
        (plumbMu ρ0 F0 α N k c *
          deriv (fun z' => Real.exp (-plumbLambda α N k c * z') *
            ∫ y in (0 : ℝ)..z', u y) z) 0) ∧
    (∀ μ : ℝ, 0 < μ → μ < Real.sqrt 2 * Real.pi * ν / D ^ 2 →
      ∃ C > 0, ∃ γ > 0, ∀ u : ℝ → ℝ → ℝ,
        ContDiff ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) →
        (∀ t : ℝ, 0 < t → ∀ z ∈ Ioo 0 D,
          deriv (fun t' => u t' z) t = plumbLinearRHS ν (plumbLambda α N k c) μ (u t) z) →
        (∀ t : ℝ, 0 ≤ t → u t 0 = 0 ∧ u t D = 0) →
        ∀ t : ℝ, 0 ≤ t →
          ∫ z in (0 : ℝ)..D, u t z ^ 2 ≤
            C * Real.exp (-γ * t) * ∫ z in (0 : ℝ)..D, u 0 z ^ 2) ∧
    (∃ μc : ℝ, ∀ μ > μc, ∃ σ : ℂ, 0 < σ.re ∧ ∃ φ : ℝ → ℂ,
      ContDiff ℝ 2 φ ∧ (∃ z ∈ Ioo 0 D, φ z ≠ 0) ∧ φ 0 = 0 ∧ φ D = 0 ∧
      ∀ z ∈ Ioo 0 D, σ * φ z = plumbLinearRHSC ν (plumbLambda α N k c) μ φ z)

end

end WantedExt.EarthScience.PlanetaryCirculationEnergeticsWanted

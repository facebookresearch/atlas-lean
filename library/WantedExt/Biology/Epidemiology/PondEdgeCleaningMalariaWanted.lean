/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

/-!
# Malaria control by periodic cleaning of fish-pond edges

The model of Antunes, Aronna and Codeço for malaria in fish-farming regions. Vegetation on the
edges of fish ponds regrows at rate $r$ and is cut back every $\tau$ days; through the larval
capacities $K_p$ and $K_w$ of ponds with and without predatory fish it drives a larva–mosquito
system, and adult mosquitoes carry malaria to humans with SIS dynamics.
`elimination_thresholds_of_periodic_cleaning` states that the vegetation converges to a
periodic profile off the cleaning times, the source's condition for extinction of the mosquito
population under that profile, and its thresholds for the infection given a positive periodic
mosquito population. It also records the source's condition for periodic bounds of the mosquito
population, `PeriodicBoundsCondition`, which no parameters satisfying `ParamHyps` meet.

## References

* F. J. P. Antunes, M. S. Aronna and C. T. Codeço, "Modeling and control of malaria dynamics
  in fish farming regions", SIAM J. Appl. Dyn. Syst. 22 (2023) 2123–2149,
  https://doi.org/10.1137/20M1376698; arXiv:2010.14366v4, Sections 2 and 3.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PondEdgeCleaningMalariaWanted

open Filter Set Topology

/-- Parameters of the malaria model with pond-edge cleaning: the vegetation growth rate $r$, the
cleaning period $\tau$ and the limiting cleaning intensity $\gamma^*$; the maximum per-capita
larval recruitment rate $\alpha$, the larva-to-adult transition rate $\nu$, the larval death rate
$\mu_L$, the maximum extra death rate $\mu_p$ of larvae in ponds with predatory fish and the adult
mosquito death rate $\mu_M$; the human-to-mosquito and mosquito-to-human transmission rates
$\beta_{hv}$ and $\beta_{vh}$ and the human recovery rate $\kappa$; and the larval capacities
$K_p(V)$ and $K_w(V)$ of ponds with and without predatory fish at vegetation level $V$. -/
structure Params where
  r : ℝ
  tau : ℝ
  gammaStar : ℝ
  alpha : ℝ
  nu : ℝ
  muL : ℝ
  muP : ℝ
  muM : ℝ
  betaHV : ℝ
  betaVH : ℝ
  kappa : ℝ
  Kp : ℝ → ℝ
  Kw : ℝ → ℝ

/-- The source's standing assumptions: the period $\tau$ and the rates $r$, $\alpha$, $\nu$,
$\mu_L$, $\mu_p$, $\mu_M$, $\beta_{hv}$, $\beta_{vh}$ and $\kappa$ are positive,
$\gamma^* \in [0, 1]$, and $K_p$, $K_w$ are positive-valued, strictly increasing and continuous
on the range $[0, 1]$ of the vegetation level. -/
structure ParamHyps (P : Params) : Prop where
  r_pos : 0 < P.r
  tau_pos : 0 < P.tau
  gammaStar_mem : P.gammaStar ∈ Icc (0 : ℝ) 1
  alpha_pos : 0 < P.alpha
  nu_pos : 0 < P.nu
  muL_pos : 0 < P.muL
  muP_pos : 0 < P.muP
  muM_pos : 0 < P.muM
  betaHV_pos : 0 < P.betaHV
  betaVH_pos : 0 < P.betaVH
  kappa_pos : 0 < P.kappa
  Kp_pos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < P.Kp v
  Kw_pos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < P.Kw v
  Kp_strictMonoOn : StrictMonoOn P.Kp (Icc 0 1)
  Kw_strictMonoOn : StrictMonoOn P.Kw (Icc 0 1)
  Kp_continuousOn : ContinuousOn P.Kp (Icc 0 1)
  Kw_continuousOn : ContinuousOn P.Kw (Icc 0 1)

/-- $t$ is a cleaning time: $t = n\tau$ for some integer $n$. -/
def IsCleaningTime (P : Params) (t : ℝ) : Prop :=
  ∃ n : ℤ, t = n * P.tau

/-- $V$ solves the vegetation model on $[0, \infty)$ with cleaning intensity $\gamma$:
$V(0) \in [0, 1]$ and $V$ is continuous from the right at $0$; $\dot V(t) = r(1 - V(t))$ at every
$t > 0$ that is not a cleaning time; and at each cleaning time $n\tau$ with $n \ge 1$ the left limit
$V(n\tau^-)$ exists and the right limit is $V(n\tau^+) = (1 - \gamma(n\tau))\,V(n\tau^-)$. The value
of $V$ at such a cleaning time is left free. -/
def IsVegetationSolution (P : Params) (γ V : ℝ → ℝ) : Prop :=
  V 0 ∈ Icc (0 : ℝ) 1 ∧ ContinuousWithinAt V (Ici 0) 0 ∧
    (∀ t ∈ Ioi (0 : ℝ), ¬ IsCleaningTime P t → HasDerivAt V (P.r * (1 - V t)) t) ∧
    ∀ n : ℕ, 0 < n → ∃ a : ℝ, Tendsto V (𝓝[<] (n * P.tau)) (𝓝 a) ∧
      Tendsto V (𝓝[>] (n * P.tau)) (𝓝 ((1 - γ (n * P.tau)) * a))

/-- The vegetation profile over one cleaning cycle,
$\phi(s) = 1 - \gamma^* e^{-rs} / (1 - (1 - \gamma^*) e^{-r\tau})$, at the time $s$ since the
last cleaning. -/
noncomputable def vegetationProfile (P : Params) (s : ℝ) : ℝ :=
  1 - P.gammaStar * Real.exp (-(P.r * s)) /
    (1 - (1 - P.gammaStar) * Real.exp (-(P.r * P.tau)))

/-- The $\tau$-periodic vegetation
$V_{\mathrm{per}}(t) = 1 - \gamma^* e^{-r(t - n\tau)} / (1 - (1 - \gamma^*) e^{-r\tau})$ for
$t \in [n\tau, (n + 1)\tau)$ and every integer $n$: the profile $\phi$ at
$t - n\tau = \tau \{t / \tau\}$, where $\{x\}$ is the fractional part of $x$. -/
noncomputable def periodicVegetation (P : Params) (t : ℝ) : ℝ :=
  vegetationProfile P (P.tau * Int.fract (t / P.tau))

/-- The larval capacity $\tilde K_p(t) = K_p(V_{\mathrm{per}}(t))$ of ponds with predatory fish
under periodic vegetation. -/
noncomputable def pondCapacity (P : Params) (t : ℝ) : ℝ :=
  P.Kp (periodicVegetation P t)

/-- The larval capacity $\tilde K_w(t) = K_w(V_{\mathrm{per}}(t))$ of ponds without predatory
fish under periodic vegetation. -/
noncomputable def otherCapacity (P : Params) (t : ℝ) : ℝ :=
  P.Kw (periodicVegetation P t)

/-- The share $\tilde K_p(t) / (\tilde K_w(t) + \tilde K_p(t))$ of recruitment into ponds with
predatory fish. -/
noncomputable def pondShare (P : Params) (t : ℝ) : ℝ :=
  pondCapacity P t / (otherCapacity P t + pondCapacity P t)

/-- The share $\tilde K_w(t) / (\tilde K_w(t) + \tilde K_p(t))$ of recruitment into ponds without
predatory fish. -/
noncomputable def otherShare (P : Params) (t : ℝ) : ℝ :=
  otherCapacity P t / (otherCapacity P t + pondCapacity P t)

/-- The right-hand side $F(t, x)$ of the $\tau$-periodic larva–mosquito system at the state
$x = (L_p, L_w, M)$ of larvae in ponds with and without predatory fish and adult mosquitoes:

$$
\dot L_p = \alpha \frac{\tilde K_p}{\tilde K_w + \tilde K_p} M \Big(1 - \frac{L_p}{\tilde K_p}\Big)
  - \big(\nu + \mu_L + \mu_p (1 - V_{\mathrm{per}})\big) L_p,
$$

$$
\dot L_w = \alpha \frac{\tilde K_w}{\tilde K_w + \tilde K_p} M \Big(1 - \frac{L_w}{\tilde K_w}\Big)
  - (\nu + \mu_L) L_w,
$$

$$
\dot M = \nu (L_p + L_w) - \mu_M M.
$$
-/
noncomputable def mosquitoField (P : Params) (t : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (P.alpha * pondShare P t * x.2.2 * (1 - x.1 / pondCapacity P t) -
      (P.nu + P.muL + P.muP * (1 - periodicVegetation P t)) * x.1,
    P.alpha * otherShare P t * x.2.2 * (1 - x.2.1 / otherCapacity P t) -
      (P.nu + P.muL) * x.2.1,
    P.nu * (x.1 + x.2.1) - P.muM * x.2.2)

/-- $x = (L_p, L_w, M)$ solves the larva–mosquito system on $[t_0, \infty)$: $x$ is continuous on
$[t_0, \infty)$ and $\dot x(t) = F(t, x(t))$ at every $t > t_0$ that is not a cleaning time. -/
def IsMosquitoSolution (P : Params) (t₀ : ℝ) (x : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContinuousOn x (Ici t₀) ∧
    ∀ t ∈ Ioi t₀, ¬ IsCleaningTime P t → HasDerivAt x (mosquitoField P t (x t)) t

/-- The bound
$\frac{\nu}{\mu_M}\big(\sup_{[0, \tau)} \tilde K_p + \sup_{[0, \tau)} \tilde K_w\big)$
on the adult mosquitoes in $K_X$. -/
noncomputable def adultBound (P : Params) : ℝ :=
  P.nu / P.muM * (sSup (pondCapacity P '' Ico 0 P.tau) + sSup (otherCapacity P '' Ico 0 P.tau))

/-- $(t, x) \in K_X$ for $x = (L_p, L_w, M)$: $t \ge 0$; $L_p, L_w, M \ge 0$;
$L_p \le \tilde K_p(t)$, $L_w \le \tilde K_w(t)$; and $M$ is at most
$\frac{\nu}{\mu_M}\big(\sup_{[0, \tau)} \tilde K_p + \sup_{[0, \tau)} \tilde K_w\big)$. -/
def InMosquitoRegion (P : Params) (t : ℝ) (x : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ x ∧ x.1 ≤ pondCapacity P t ∧ x.2.1 ≤ otherCapacity P t ∧ x.2.2 ≤ adultBound P

/-- The basic offspring number $\mathcal N = \alpha \nu / (\mu_M (\nu + \mu_L))$. -/
noncomputable def offspringNumber (P : Params) : ℝ :=
  P.alpha * P.nu / (P.muM * (P.nu + P.muL))

/-- The modified offspring number $\nu \alpha / (\mu_M (\nu + \mu_L + \mu_p (1 - v)))$ at
vegetation level $v$; at $v = V_{\mathrm{per}}(t)$ it is $\mathcal N_p(t)$. -/
noncomputable def pondOffspringNumber (P : Params) (v : ℝ) : ℝ :=
  P.nu * P.alpha / (P.muM * (P.nu + P.muL + P.muP * (1 - v)))

/-- The ratio
$\theta = (\tilde K_w(\tau^-) + \tilde K_p(\tau^-)) / (\tilde K_w(0) + \tilde K_p(0))$, the left
limits at $\tau$ taken as $\tilde K_w(\tau^-) = K_w(\phi(\tau))$ and
$\tilde K_p(\tau^-) = K_p(\phi(\tau))$. -/
noncomputable def capacityRatio (P : Params) : ℝ :=
  (P.Kw (vegetationProfile P P.tau) + P.Kp (vegetationProfile P P.tau)) /
    (otherCapacity P 0 + pondCapacity P 0)

/-- The extinction condition

$$
\mathcal N \sup_{t \in [0, \tau)} \frac{\tilde K_w(t)}{\tilde K_w(t) + \tilde K_p(t)}
  + \mathcal N_p(\tau^-) \sup_{t \in [0, \tau)} \frac{\tilde K_p(t)}{\tilde K_w(t) + \tilde K_p(t)}
  \le 1,
$$

where $\mathcal N_p(\tau^-)$ is the modified offspring number at the left limit
$V_{\mathrm{per}}(\tau^-) = \phi(\tau)$. -/
def ExtinctionCondition (P : Params) : Prop :=
  offspringNumber P * sSup (otherShare P '' Ico 0 P.tau) +
      pondOffspringNumber P (vegetationProfile P P.tau) * sSup (pondShare P '' Ico 0 P.tau) ≤ 1

/-- The condition for periodic bounds

$$
\frac{\inf_{t \in [0, \tau)} \tilde K_w(t) / (\tilde K_w(t) + \tilde K_p(t))}
    {\mathcal N^{-1} + \theta}
  + \frac{\inf_{t \in [0, \tau)} \tilde K_p(t) / (\tilde K_w(t) + \tilde K_p(t))}
    {\mathcal N_p(0)^{-1} + \theta} > 1,
$$

with $\theta$ the `capacityRatio`.

No parameters satisfying `ParamHyps` meet this condition. The two shares are nonnegative and add
up to one at each time, so the two infima add up to at most one. The profile $\phi$ is
nondecreasing and $K_p$, $K_w$ are increasing, so $\theta \ge 1$; both offspring numbers are
positive, so both denominators exceed one. The left side is therefore less than one. -/
def PeriodicBoundsCondition (P : Params) : Prop :=
  1 < sInf (otherShare P '' Ico 0 P.tau) / ((offspringNumber P)⁻¹ + capacityRatio P) +
    sInf (pondShare P '' Ico 0 P.tau) /
      ((pondOffspringNumber P (periodicVegetation P 0))⁻¹ + capacityRatio P)

/-- $u$ is asymptotically $\tau$-periodic: $u(t) - p(t) \to 0$ as $t \to \infty$ for some
$\tau$-periodic $p$. -/
def IsAsymptoticallyPeriodic (τ : ℝ) (u : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ p : ℝ → ℝ × ℝ × ℝ, Function.Periodic p τ ∧ Tendsto (fun t => u t - p t) atTop (𝓝 0)

/-- $(L_p, L_w, M)$ is a strictly positive $\tau$-periodic solution of the larva–mosquito
system: it is $\tau$-periodic, solves the system on $[0, \infty)$, and
$L_p(t), L_w(t), M(t) > 0$ for every $t$. -/
def IsPositivePeriodicMosquitoSolution (P : Params) (Lp Lw M : ℝ → ℝ) : Prop :=
  Function.Periodic (fun t => (Lp t, Lw t, M t)) P.tau ∧
    IsMosquitoSolution P 0 (fun t => (Lp t, Lw t, M t)) ∧ ∀ t, 0 < Lp t ∧ 0 < Lw t ∧ 0 < M t

/-- The right-hand side of the infection system at the state $y = (M_I, I)$ of infected
mosquitoes and the infected fraction of humans, given the mosquito population $M_{\mathrm{per}}$:
$\dot M_I = \beta_{hv} I (M_{\mathrm{per}} - M_I) - \mu_M M_I$ and
$\dot I = \beta_{vh} (1 - I) M_I - \kappa I$. -/
noncomputable def infectionField (P : Params) (Mper : ℝ → ℝ) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (P.betaHV * y.2 * (Mper t - y.1) - P.muM * y.1, P.betaVH * (1 - y.2) * y.1 - P.kappa * y.2)

/-- $y = (M_I, I)$ solves the infection system on $[t_0, \infty)$: it has derivative
$\dot y(t)$ given by the infection right-hand side at every $t \ge t_0$, one-sided at $t_0$. -/
def IsInfectionSolution (P : Params) (Mper : ℝ → ℝ) (t₀ : ℝ) (y : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ Ici t₀, HasDerivWithinAt y (infectionField P Mper t (y t)) (Ici t₀) t

/-- $(t, y) \in K_Y$ for $y = (M_I, I)$: $t \ge 0$, $0 \le M_I \le M_{\mathrm{per}}(t)$ and
$0 \le I \le 1$. -/
def InInfectionRegion (Mper : ℝ → ℝ) (t : ℝ) (y : ℝ × ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ y ∧ y.1 ≤ Mper t ∧ y.2 ≤ 1

/-- The time-dependent reproduction number
$\mathcal R(t) = \sqrt{\beta_{vh} \beta_{hv} M_{\mathrm{per}}(t) / (\kappa \mu_M)}$. -/
noncomputable def reproductionNumber (P : Params) (Mper : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (P.betaVH * P.betaHV * Mper t / (P.kappa * P.muM))

/-- **Elimination thresholds for mosquitoes and malaria under periodic pond-edge cleaning.**
Assume `ParamHyps` (positive rates and period, $\gamma^* \in [0, 1]$, and $K_p$, $K_w$
positive-valued, strictly increasing and continuous on $[0, 1]$), and let the cleaning intensity
$\gamma$ take values in $[0, 1]$ on $[0, \infty)$ with $\gamma(t) \to \gamma^*$. Then:

1. Every solution $V$ of the vegetation model converges to $V_{\mathrm{per}}$ away from the
   cleaning times: for every $\varepsilon > 0$ there is $T$ with
   $|V(t) - V_{\mathrm{per}}(t)| < \varepsilon$ at every $t \ge T$ that is not a cleaning time.
2. Under `ExtinctionCondition`, every solution $x$ of the larva–mosquito system on
   $[t_0, \infty)$ with $(t_0, x(t_0)) \in K_X$ (`InMosquitoRegion`) tends to $0$.
3. Under `PeriodicBoundsCondition`, every such solution with $x(t_0) \ne 0$ lies, componentwise
   at every $t \ge t_0$, between two solutions of the larva–mosquito system on $[t_0, \infty)$
   that are asymptotically $\tau$-periodic. This item has no content: it keeps the source's
   condition, but no parameters satisfying `ParamHyps` meet it (see `PeriodicBoundsCondition`).
4. For every strictly positive $\tau$-periodic solution $(L_p, L_w, M_{\mathrm{per}})$ of the
   larva–mosquito system: if $\sup_{[0, \tau)} \mathcal R \le 1$, every solution of the
   infection system on $[t_0, \infty)$ with $(t_0, y(t_0)) \in K_Y$ (`InInfectionRegion`)
   tends to $0$; and if $\inf_{[0, \tau)} \mathcal R > 1$, the infection system has a
   $\tau$-periodic solution $y_{\mathrm{per}}$ on $[0, \infty)$, with both components strictly
   positive at every time, such that $y(t) - y_{\mathrm{per}}(t) \to 0$ for every solution $y$ on
   $[t_0, \infty)$ with $(t_0, y(t_0)) \in K_Y$ and $y(t_0) \ne 0$.

The cleaning times are $n\tau$ for integers $n$. The maxima and minima over $[0, \tau)$ of the
source are written as suprema and infima, and its left limits at $\tau$ as values at
$\phi(\tau)$. The value of a vegetation solution at a cleaning time is left free, so item 1
compares the two functions off the cleaning times only. The positive periodic mosquito solution
in item 4 is a hypothesis: the source does not prove that one exists.

Source: F. J. P. Antunes, M. S. Aronna and C. T. Codeço, *Modeling and control of malaria
dynamics in fish farming regions*, SIAM J. Appl. Dyn. Syst. 22 (2023) 2123–2149,
https://doi.org/10.1137/20M1376698; numbering of arXiv:2010.14366v4: systems (2.2) and (2.3),
Proposition 3.1, Theorem 3.2 with system (3.3), the set (3.4) and $\mathcal N_p$ (3.5),
Remark 3.3, and Theorem 3.4 with system (3.8). -/
theorem_wanted elimination_thresholds_of_periodic_cleaning (P : Params) (hP : ParamHyps P)
    (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ t → γ t ∈ Icc (0 : ℝ) 1)
    (hγ_lim : Tendsto γ atTop (𝓝 P.gammaStar)) :
    (∀ V : ℝ → ℝ, IsVegetationSolution P γ V → ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T,
        ¬ IsCleaningTime P t → |V t - periodicVegetation P t| < ε) ∧
      (ExtinctionCondition P → ∀ (t₀ : ℝ) (x : ℝ → ℝ × ℝ × ℝ),
        InMosquitoRegion P t₀ (x t₀) → IsMosquitoSolution P t₀ x → Tendsto x atTop (𝓝 0)) ∧
      (PeriodicBoundsCondition P → ∀ (t₀ : ℝ) (x : ℝ → ℝ × ℝ × ℝ),
        InMosquitoRegion P t₀ (x t₀) → x t₀ ≠ 0 → IsMosquitoSolution P t₀ x →
        ∃ lo hi : ℝ → ℝ × ℝ × ℝ, IsMosquitoSolution P t₀ lo ∧ IsMosquitoSolution P t₀ hi ∧
          IsAsymptoticallyPeriodic P.tau lo ∧ IsAsymptoticallyPeriodic P.tau hi ∧
          ∀ t ≥ t₀, lo t ≤ x t ∧ x t ≤ hi t) ∧
      ∀ Lp Lw Mper : ℝ → ℝ, IsPositivePeriodicMosquitoSolution P Lp Lw Mper →
        (sSup (reproductionNumber P Mper '' Ico 0 P.tau) ≤ 1 →
          ∀ (t₀ : ℝ) (y : ℝ → ℝ × ℝ), InInfectionRegion Mper t₀ (y t₀) →
            IsInfectionSolution P Mper t₀ y → Tendsto y atTop (𝓝 0)) ∧
        (1 < sInf (reproductionNumber P Mper '' Ico 0 P.tau) →
          ∃ yper : ℝ → ℝ × ℝ, Function.Periodic yper P.tau ∧
            IsInfectionSolution P Mper 0 yper ∧ (∀ t, 0 < (yper t).1 ∧ 0 < (yper t).2) ∧
            ∀ (t₀ : ℝ) (y : ℝ → ℝ × ℝ), InInfectionRegion Mper t₀ (y t₀) → y t₀ ≠ 0 →
              IsInfectionSolution P Mper t₀ y → Tendsto (fun t => y t - yper t) atTop (𝓝 0))

end WantedExt.Biology.Epidemiology.PondEdgeCleaningMalariaWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRSDiseaseMortality
public import MathlibExt.Dynamics.LaSalle
public import MathlibExt.GameTheory.EvolutionaryDynamicsModel
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ClusterPt

@[expose] public section

namespace WantedExt.Biology.EpidemicPopulationGameDiseaseMortalityWanted

open Set Filter Topology
open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.GameTheory.EvolutionaryDynamicsModel
open Domains.Biology.Epidemiology.SIRSDiseaseMortality

/-- **Global stability of an epidemic population game with disease deaths.** Let there be $n \ge 2$
strategies $1, \dots, n$, with strictly increasing transmission rates
$\vec\beta_1 < \dots < \vec\beta_n$ and strictly decreasing inherent costs $c_1 > \dots > c_n$. Set
$\tilde c_i = c_i - c_n$ and $\mathcal B(x) = \vec\beta^{T} x$, with population states $x$ in the
simplex $\mathbb X$. Let the rates of the revision protocol $\mathcal T$ be nonnegative and bounded
by a positive constant on $\mathbb X$, and let $\mathcal T$ be Lipschitz on
$\mathbb X \times \mathbb R^n$, with the max norm on pairs and the sup norm on vectors. Let
$V(x, p)$ be the mean dynamic of $\mathcal T$, with
$V_i = \sum_{j \ne i} x_j \mathcal T_{ji}(x, p) - x_i \sum_{j \ne i} \mathcal T_{ij}(x, p)$. Assume
$\mathcal T$ is Nash stationary: for $x \in \mathbb X$, $V(x, p) = 0$ exactly when $x$ is a best
response to $p$. Assume $\mathcal T$ is $\delta$-passive with storage $\mathcal S$ and dissipation
$\mathcal P$: on $\mathbb X \times \mathbb R^n$, $\mathcal S \ge 0$ and $\mathcal P \ge 0$, each
vanishing exactly where $V$ does, and at each such $(x, p)$ the storage has a derivative $D$ within
$\mathbb X \times \mathbb R^n$ with $D(V(x, p), u) \le -\mathcal P(x, p) + u^{T} V(x, p)$ for every
$u$. Assume also that $\mathcal P$ is Lipschitz on $\mathbb X \times \mathbb R^n$ and that
$\mathcal P(x, p) \le \mathcal P(x, \alpha p)$ for $x \in \mathbb X$, every $p$ and every
$\alpha \ge 1$.

For the parameters $\theta, \zeta, \gamma, \psi, \delta$ of the normalized SIRS model with disease
deaths, with $\sigma = \theta + \gamma + \delta$ and $\omega = \theta + \psi$, assume
$\theta \ge 0$, $0 < \delta < \gamma$, $\delta < \omega$ and $\sigma < \vec\beta_1$; $\zeta$ and
$\psi$ are otherwise unrestricted. Assume the consecutive marginal cost ratios
$m_i = (c_i - c_{i+1})/(\vec\beta_{i+1} - \vec\beta_i)$ strictly decrease: $m_i > m_{i+1}$ for
$1 \le i \le n - 2$. Let $\upsilon > 0$ and $0 < c^* < \tilde c_1$, with $c^* \ne \tilde c_i$ for
every $i$. Then $\mathcal B$ has a unique minimizer $x^*$ over the feasible states $x \in \mathbb X$
with $\tilde c^{T} x \le c^*$; it satisfies $\tilde c^{T} x^* = c^*$, gives positive weight to
exactly two adjacent strategies and zero weight to the others, and
$\hat I_{\mathcal B(x^*)} \le \hat I_{\mathcal B(x)}$ for every feasible $x$, where
$(\hat I_b, \hat R_b)$ is the endemic equilibrium at transmission rate $b$.

Let $r^*$ be a reward vector with $r^*_i = \tilde c_i$ for every $i$ with $x^*_i \ne 0$ (for every
$i$ when $n = 2$), and with $r^*_i < \tilde c_i$ for every $i$ with $x^*_i = 0$ when $n > 2$. Put
$\beta^* = \mathcal B(x^*)$, $(I^*, R^*) = (\hat I_{\beta^*}, \hat R_{\beta^*})$,
$r(q) = q \vec\beta + r^*$ and $p(q) = r(q) - c$. Let
$\mathscr S(I, R, b) = \mathscr V_b(I, R) + \frac{\upsilon^2}{2}(b - \beta^*)^2$, where
$\mathscr V_b(I, R) = (I - \hat I_b) + \hat I_b \log(\hat I_b / I) + \frac{a_b}{2}(R - \hat R_b)^2$
and $a_b = b / (\gamma + \delta \hat R_b)$, and set $G(I, R, b) = -\partial_b \mathscr S(I, R, b)$
and $\mathcal L(I, R, x, q) = \mathscr S(I, R, \mathcal B(x)) + \mathcal S(x, p(q))$. The coupled
field $F(I, R, x, q)$ has the components $(\mathcal B(x)(1 - I - R) + \delta I - \sigma) I$,
$\gamma I - \omega R + \delta R I$, $V(x, p(q))$ and $G(I, R, \mathcal B(x))$. A forward trajectory
$y(t) = (I, R, x, q)(t)$ satisfies $\dot y = F(y)$ for $t \ge 0$, with derivatives within
$[0, \infty)$ and so the right derivative at $t = 0$, and keeps $x(t)$ in $\mathbb X$. The state
space is $\mathbb Y = \{(I, R, x, q) : 0 < I \le 1,\ 0 \le R \le 1 - I,\ x \in \mathbb X\}$.

Then $e^* = (I^*, R^*, x^*, 0)$ lies in $\mathbb Y$ and $F(e^*) = 0$; on $\mathbb Y$,
$\mathcal L \ge 0$ and $\mathcal L(y) = 0$ exactly when $y = e^*$; a forward trajectory exists from
every initial state in $\mathbb Y$; and every forward trajectory starting in $\mathbb Y$ stays in
$\mathbb Y$ for $t \ge 0$, has $e^*$ as a cluster point as $t \to \infty$ and no other cluster
point, and satisfies $(I, R, x, q, \mathcal B(x))(t) \to (I^*, R^*, x^*, 0, \beta^*)$,
$r(q(t))^{T} x(t) \to c^*$ and $\frac{1}{t}\int_0^t r(q(s))^{T} x(s)\,ds \to c^*$.

Source: J. Certório, N. C. Martins and R. J. La, "Epidemic Population Games With
Nonnegligible Disease Death Rate", IEEE Control Systems Letters 6 (2022), 3229–3234,
https://doi.org/10.1109/lcsys.2022.3183477; arXiv:2204.00953,
https://doi.org/10.48550/arXiv.2204.00953, Sections II–IV, Assumptions 1–4,
Definition 3, Theorem 1 and equations (18)–(23). The source does not prove that forward
trajectories exist, or the minimality clause; those are derived here. -/
theorem_wanted global_asymptotic_stability
    (n : ℕ) (params : Parameters) (β c : Fin (n + 2) → ℝ) (cstar υ : ℝ)
    (T : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) →
      Fin (n + 2) → Fin (n + 2) → ℝ)
    (S dissipation : (Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ) → ℝ)
    (hβ : StrictMono β) (hc : StrictAnti c)
    (hTbounded : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ simplex (n + 2), ∀ p i j,
      0 ≤ T x p i j ∧ T x p i j ≤ M)
    (hTlip : ∃ K, LipschitzOnWith K
      (fun z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ) => T z.1 z.2)
      (simplex (n + 2) ×ˢ univ))
    (hNS : IsNashStationary T) (hpassive : IsDeltaPassive T S dissipation)
    (hPlip : ∃ K, LipschitzOnWith K dissipation (simplex (n + 2) ×ˢ univ))
    (hhomogeneous : ∀ x ∈ simplex (n + 2), ∀ p : Fin (n + 2) → ℝ,
      ∀ α : ℝ, 1 ≤ α → dissipation (x, p) ≤ dissipation (x, α • p))
    (hθ : 0 ≤ params.θ) (hδ : 0 < params.δ)
    (hδγ : params.δ < params.γ) (hδω : params.δ < params.ω)
    (hσβ : params.σ < β 0)
    (hmarginal : ∀ i : Fin n,
      (c i.castSucc.castSucc - c i.castSucc.succ) /
          (β i.castSucc.succ - β i.castSucc.castSucc) >
        (c i.castSucc.succ - c i.succ.succ) / (β i.succ.succ - β i.castSucc.succ))
    (hυ : 0 < υ) (hcstar0 : 0 < cstar)
    (hcstar1 : cstar < c 0 - c (Fin.last (n + 1)))
    (hcstar_ne : ∀ i, cstar ≠ c i - c (Fin.last (n + 1))) :
    let ctilde : Fin (n + 2) → ℝ := fun i => c i - c (Fin.last (n + 1))
    let B : (Fin (n + 2) → ℝ) → ℝ := fun x => β ⬝ᵥ x
    let feasible : Set (Fin (n + 2) → ℝ) :=
      {x | x ∈ simplex (n + 2) ∧ ctilde ⬝ᵥ x ≤ cstar}
    ∃ xstar : Fin (n + 2) → ℝ,
      xstar ∈ feasible ∧ IsMinOn B feasible xstar ∧
      (∀ x ∈ feasible, IsMinOn B feasible x → x = xstar) ∧
      ctilde ⬝ᵥ xstar = cstar ∧
      (∃ i : Fin (n + 1), 0 < xstar i.castSucc ∧ 0 < xstar i.succ ∧
        ∀ j, j ≠ i.castSucc → j ≠ i.succ → xstar j = 0) ∧
      (∀ x ∈ feasible, endemicI params (B xstar) ≤ endemicI params (B x)) ∧
      ∀ rstar : Fin (n + 2) → ℝ,
        (∀ i, xstar i ≠ 0 ∨ n = 0 → rstar i = ctilde i) →
        (∀ i, 0 < n → xstar i = 0 → rstar i < ctilde i) →
        let βstar := B xstar
        let reward : ℝ → Fin (n + 2) → ℝ := fun q i => q * β i + rstar i
        let payoff : ℝ → Fin (n + 2) → ℝ := fun q i => reward q i - c i
        let storage : ℝ → ℝ → ℝ → ℝ := fun I R b =>
          lyapunov params b I R + υ ^ 2 / 2 * (b - βstar) ^ 2
        let G : ℝ → ℝ → ℝ → ℝ := fun I R b => -deriv (storage I R) b
        let Y : Set (ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ) :=
          {y | 0 < y.1 ∧ y.1 ≤ 1 ∧ 0 ≤ y.2.1 ∧ y.2.1 ≤ 1 - y.1 ∧
            y.2.2.1 ∈ simplex (n + 2)}
        let F : (ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ) →
            ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ := fun y =>
          ((B y.2.2.1 * (1 - y.1 - y.2.1) + params.δ * y.1 - params.σ) * y.1,
            params.γ * y.1 - params.ω * y.2.1 + params.δ * y.2.1 * y.1,
            meanDynamic T y.2.2.1 (payoff y.2.2.2), G y.1 y.2.1 (B y.2.2.1))
        let L : (ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ) → ℝ := fun y =>
          storage y.1 y.2.1 (B y.2.2.1) + S (y.2.2.1, payoff y.2.2.2)
        let e : ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ :=
          (endemicI params βstar, endemicR params βstar, xstar, 0)
        let solution : (ℝ → ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ) → Prop := fun z =>
          IsIntegralCurveOn z (fun _ => F) (Ici 0) ∧
            ∀ t, 0 ≤ t → (z t).2.2.1 ∈ simplex (n + 2)
        e ∈ Y ∧ F e = 0 ∧
        (∀ y ∈ Y, 0 ≤ L y ∧ (L y = 0 ↔ y = e)) ∧
        (∀ y₀ ∈ Y, ∃ z : ℝ → ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ,
          z 0 = y₀ ∧ solution z) ∧
        ∀ z : ℝ → ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ,
          solution z → z 0 ∈ Y →
          (∀ t, 0 ≤ t → z t ∈ Y) ∧
          MapClusterPt e atTop z ∧ (∀ y, MapClusterPt y atTop z → y = e) ∧
          Tendsto (fun t => ((z t).1, (z t).2.1, (z t).2.2.1, (z t).2.2.2,
              B (z t).2.2.1)) atTop
            (𝓝 (endemicI params βstar, endemicR params βstar, xstar, 0, βstar)) ∧
          Tendsto (fun t => reward (z t).2.2.2 ⬝ᵥ (z t).2.2.1) atTop (𝓝 cstar) ∧
          Tendsto (fun t => t⁻¹ * ∫ s in (0 : ℝ)..t,
            reward (z s).2.2.2 ⬝ᵥ (z s).2.2.1) atTop (𝓝 cstar)

end WantedExt.Biology.EpidemicPopulationGameDiseaseMortalityWanted

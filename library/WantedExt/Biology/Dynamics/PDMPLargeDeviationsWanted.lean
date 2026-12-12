/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-! # Large deviation principle for piecewise-deterministic reaction networks

A reaction network whose rates depend on continuous variables driven by an ODE is a
piecewise-deterministic Markov process. Consider the scaled reaction counts, concentrations and
continuous variables as the system size $N$ grows. Under the regularity, initialization and noise
assumptions of `pdmp_large_deviations`, that statement asks for the upper large deviation bound on
closed sets and the lower bound on open sets of paths along which the rates stay positive, with the
rate function $\sum_\alpha \int \ell(\dot z_\alpha/\lambda_\alpha)\lambda_\alpha$ of Sanov
type. It is not an unrestricted large deviation principle.

## References

* G. Barbet, J. MacLaurin and M. Silverstein, "Large deviations of piecewise-deterministic Markov
  processes with application to stochastic calcium waves", arXiv:2406.12493, Section 1 (model and
  notation), Theorem 1.1, Lemma 1.2 and Section 1.1 (rate function), Lemmas 3.1–3.3 (two-state
  channels). Published as G. Barbet, J. MacLaurin, M. Silverstein and P. Vilanova, *Journal of
  Mathematical Biology* 93 (2026), 41, https://doi.org/10.1007/s00285-026-02446-7.
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.PDMPLargeDeviationsWanted

open MeasureTheory ProbabilityTheory Set

/-! ### The Skorokhod metric -/

/-- The log-slopes of a time change of $[0, T]$, whose supremum is its slope norm. -/
def slopes (T : ℝ) (lam : ℝ → ℝ) : Set ℝ :=
  {r | ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T, s < t ∧ r = |Real.log ((lam t - lam s) / (t - s))|}

/-- A time change of $[0, T]$: a continuous strictly increasing map of $[0, T]$ onto itself whose
log-slopes are bounded, which is Billingsley's class $\Lambda^\circ_T$. Boundedness is part of
the definition because an unbounded set of slopes has no supremum in $\mathbb R$, and the
convention $\sup \emptyset$-style junk value would give such a time change slope norm $0$. -/
def IsReparam (T : ℝ) (lam : ℝ → ℝ) : Prop :=
  ContinuousOn lam (Icc 0 T) ∧ (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → lam s < lam t) ∧
    lam 0 = 0 ∧ lam T = T ∧ BddAbove (slopes T lam)

/-- Billingsley's slope norm of a time change,
$\|\lambda\|^\circ_T = \sup_{s < t}\bigl|\log\frac{\lambda(t)-\lambda(s)}{t-s}\bigr|$. -/
noncomputable def reparamNorm (T : ℝ) (lam : ℝ → ℝ) : ℝ :=
  sSup (slopes T lam)

/-- The Skorokhod $J_1$ metric on càdlàg paths over $[0, T]$,
$d^\circ_T(f, g) = \inf_\lambda \max\{\|\lambda\|^\circ_T, \sup_{s \le T}|f(s) - g(\lambda(s))|\}$.

The source's display writes a minimum between the two quantities; Billingsley's metric, which it
cites and which is a metric, takes their maximum, as here.

Source: G. Barbet, J. MacLaurin and M. Silverstein, "Large deviations of piecewise-deterministic
Markov processes with application to stochastic calcium waves", arXiv:2406.12493, Section 1,
Notation; P. Billingsley, *Convergence of Probability Measures*, 2nd ed. (1999), Chapters 12
and 16. -/
noncomputable def skorokhodDist (T : ℝ) (f g : ℝ → ℝ) : ℝ :=
  sInf {r | ∃ lam, IsReparam T lam ∧
    r = max (reparamNorm T lam) (sSup {c | ∃ s ∈ Icc 0 T, c = |f s - g (lam s)|})}

/-- The taper $g_a$ of Billingsley's construction: $1$ on $[0, a-1]$, $a - t$ on $[a-1, a]$ and
$0$ beyond $a$. -/
noncomputable def taper (a : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a - 1 then 1 else if a ≤ t then 0 else a - t

/-- The Skorokhod $J_1$ metric on càdlàg paths over $[0, \infty)$,
$d^\circ_\infty(f, g) = \sum_{a \ge 1} \min\{2^{-a}, d^\circ_a(g_a f, g_a g)\}$, which metrizes
the $J_1$ topology there.

Source: G. Barbet, J. MacLaurin and M. Silverstein, "Large deviations of piecewise-deterministic
Markov processes with application to stochastic calcium waves", arXiv:2406.12493, Section 1,
Notation. -/
noncomputable def skorokhodDistInf (f g : ℝ → ℝ) : ℝ :=
  ∑' a : ℕ, min ((2 : ℝ) ^ (-(a : ℤ) - 1))
    (skorokhodDist (a + 1) (fun t => taper (a + 1) t * f t) fun t => taper (a + 1) t * g t)

/-! ### The model and its path space -/

variable {M d m : ℕ}

/-- A path of the piecewise-deterministic reaction network: scaled reaction counts $z$,
concentrations $x$ and continuous variables $u$. Each $z_\alpha$ is càdlàg, non-decreasing and
starts at $0$; $x$ is càdlàg, nonnegative and satisfies
$x(t) = x(0) + \sum_\alpha z_\alpha(t)\xi_\alpha$; and $u$ is continuous, starts at $\hat u_0$ and
solves $\dot u = A(u, x)$ off the jump times of $x$, being $C^1$ between them for continuous $A$.

Source: G. Barbet, J. MacLaurin and M. Silverstein, "Large deviations of piecewise-deterministic
Markov processes with application to stochastic calcium waves", arXiv:2406.12493, Section 1.1,
the state space $\Upsilon$ of Lemma 1.2. -/
structure IsPath (ξ : Fin M → Fin d → ℤ) (A : (Fin m → ℝ) → (Fin d → ℝ) → Fin m → ℝ)
    (uhat0 : Fin m → ℝ) (z : Fin M → ℝ → ℝ) (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) : Prop where
  /-- Each reaction counter is right-continuous on $[0, \infty)$. -/
  cadlag_z : ∀ α, ∀ t ≥ (0 : ℝ), ContinuousWithinAt (z α) (Ici t) t
  /-- Each reaction counter has a left limit at every positive time. -/
  left_limits_z : ∀ α, ∀ t > (0 : ℝ), ∃ L, Filter.Tendsto (z α) (nhdsWithin t (Iio t)) (nhds L)
  /-- Each reaction counter starts at `0` and never decreases. -/
  mono_z : ∀ α, z α 0 = 0 ∧ ∀ s ≥ (0 : ℝ), ∀ t ≥ s, z α s ≤ z α t
  /-- The concentration is right-continuous and nonnegative. -/
  cadlag_x : ∀ t ≥ (0 : ℝ), ContinuousWithinAt x (Ici t) t ∧ ∀ i, 0 ≤ x t i
  /-- The concentration has a left limit at every positive time. -/
  left_limits_x : ∀ t > (0 : ℝ), ∃ L, Filter.Tendsto x (nhdsWithin t (Iio t)) (nhds L)
  /-- The concentration is the initial one displaced by the reactions that have fired. -/
  stoichiometry : ∀ t ≥ (0 : ℝ), ∀ i, x t i = x 0 i + ∑ α, z α t * (ξ α i : ℝ)
  /-- The continuous variables are continuous and start at `uhat0`. -/
  continuous_u : ContinuousOn u (Ici 0) ∧ u 0 = uhat0
  /-- Between the jumps of the concentration, the continuous variables solve the ODE. -/
  ode_u : ∀ t > (0 : ℝ), ContinuousAt x t →
    HasDerivAt u (A (u t) (x t)) t

/-- The distance on the path space: the largest Skorokhod distance between the reaction counters,
together with the distance between the initial concentrations, which the page's
$x(t) = x(0) + \sum_\alpha z_\alpha(t)\xi_\alpha$ leaves free.

This is a pseudometric on representatives, since paths that differ only before time $0$ have
distance zero. It is weaker than the product of the Skorokhod $J_1$
topologies of the page, which topologizes the concentration too: counters that converge in
$J_1$ with their jumps in different orders can give concentrations that do not. If $A$ is uniformly
Lipschitz, as in `pdmp_large_deviations`, the two agree at every path whose counters are
continuous, where $J_1$ convergence is uniform convergence on compact sets, and that includes
every path of finite rate. `IsPath` alone does not give this, because `pathDist` does not see $u$:
for $A(u, x) = 2\sqrt{|u|}$, constant $x$ and counters equal to zero, both $u = 0$ and $u = t^2$
solve the equation from $0$. -/
noncomputable def pathDist (zx : (Fin M → ℝ → ℝ) × (ℝ → Fin d → ℝ))
    (zx' : (Fin M → ℝ → ℝ) × (ℝ → Fin d → ℝ)) : ℝ :=
  (⨆ α, skorokhodDistInf (zx.1 α) (zx'.1 α)) + ‖zx.2 0 - zx'.2 0‖

/-! ### The rate function -/

/-- The rate function of the large deviation principle,
$$\mathcal J(z, x, u) = \sum_\alpha \int_0^\infty
\ell\Bigl(\frac{\dot z_\alpha(r)}{\lambda_\alpha(x(r), u(r))}\Bigr)\lambda_\alpha(x(r), u(r))\,dr,$$
taken over the times where no $\dot z_\alpha$ is positive while its rate vanishes. For $a \ge 0$,
$\ell(a) = a\log a + 1 - a$ is the Cramér function of the unit Poisson law, with $\ell(0) = 1$;
it is Mathlib's `InformationTheory.klFun`.

`IsRateFunction lam xhat0 z x u J` says that $J$ is this value at the path, and that $J$ is
infinite — here, that no $J$ satisfies the clause — unless $x(0) = \hat x_0$, every $z_\alpha$ is
absolutely continuous on every $[0, t]$ with a.e. derivative $\dot z_\alpha$ (written as the
integral of a locally integrable $\dot z_\alpha$), the set of times at which some
$\dot z_\alpha \ne 0$ while $\lambda_\alpha(x, u) = 0$ is Lebesgue null, and every integrand is
integrable on $(0, \infty)$. The value is carried as a predicate rather than as an
$\mathbb R_{\ge 0}^\infty$-valued function, so that the infinite case is the absence of a finite
value; in particular a path whose cost diverges has no $J$, instead of the $0$ that a
non-integrable Bochner integral would give.

Source: G. Barbet, J. MacLaurin and M. Silverstein, "Large deviations of piecewise-deterministic
Markov processes with application to stochastic calcium waves", arXiv:2406.12493, Section 1.1,
the rate function and the exceptional set. -/
def IsRateFunction (lam : (Fin d → ℝ) → (Fin m → ℝ) → Fin M → ℝ) (xhat0 : Fin d → ℝ)
    (z : Fin M → ℝ → ℝ) (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) (J : ℝ) : Prop :=
  x 0 = xhat0 ∧
    (∃ zdot : Fin M → ℝ → ℝ,
      (∀ α, ∀ t ≥ (0 : ℝ), IntegrableOn (zdot α) (Ioc 0 t) ∧
        z α t = z α 0 + ∫ r in Ioc (0 : ℝ) t, zdot α r) ∧
      volume {t : ℝ | 0 ≤ t ∧ ∃ α, zdot α t ≠ 0 ∧ lam (x t) (u t) α = 0} = 0 ∧
      (∀ α, IntegrableOn
        (fun r => InformationTheory.klFun (zdot α r / lam (x r) (u r) α) * lam (x r) (u r) α)
        (Ioi (0 : ℝ))) ∧
      J = ∑ α, ∫ r in Ioi (0 : ℝ),
        InformationTheory.klFun (zdot α r / lam (x r) (u r) α) * lam (x r) (u r) α)

/-! ### The large deviation principle -/

/-- **Large deviation principle for piecewise-deterministic reaction networks.** Consider a
reaction network with $M$ reactions of reaction vectors $\xi_\alpha \in \mathbb Z^d$ and rates
$\lambda_\alpha(x, u) \ge 0$, coupled to continuous variables $u \in \mathbb R^m$ driven by
$\dot u = A(u, x)$, with:

* rates nonnegative and bounded by $K$, and vanishing at a state the chain of size $N$ can
  occupy — a nonnegative point of the lattice $\hat x^N_0 + N^{-1}\mathbb Z^d$ — whenever the
  reaction would make a concentration negative, as the source's model asks;
* $A$ continuous with $\|A(u, x)\| \le K(1 + \|u\|)$;
* $A$ and $\lambda$ uniformly Lipschitz in $(u, x)$;
* non-random initial conditions $u(0) = \hat u_0$ and $x^N(0) = \hat x^N_0 \to \hat x_0$, with
  $z(0) = 0$.

For each system size $N$, let $(z^N, x^N, u^N)$ be the process on a probability space
$(\Omega, \mathbb P)$: a path of the model (`IsPath`) for every outcome, with the reaction
counters given by the random time change
$z^N_\alpha(t) = N^{-1} Y^N_\alpha\bigl(N\int_0^t \lambda_\alpha(x^N(s), u^N(s))\,ds\bigr)$ of
processes $Y^N_\alpha$ that are independent across reactions, start at $0$, have independent
increments, whose increment over $[s, t]$ is Poisson with mean $t - s$, and whose paths are almost
surely càdlàg on $[0, \infty)$: independent unit-intensity Poisson processes. The path condition is
needed: the laws at fixed times do not determine the values at random times, and the time change
reads $Y^N_\alpha$ at random times.

Let $\mathcal A$ and $\mathcal O$ be sets of paths, $\mathcal A$ closed and $\mathcal O$ open for
the pseudometric `pathDist` on representatives of paths (closedness and openness are spelled out
with that pseudometric, so no topology instance is needed), and suppose the rates stay
bounded away from zero on $\mathcal A \cup \mathcal O$ over every finite time window. Then, with
$\mathcal J$ the rate function (`IsRateFunction`),

$$\limsup_N N^{-1}\log\mathbb P\bigl((z^N, x^N, u^N) \in \mathcal A\bigr)
  \le -\inf_{\mathcal A}\mathcal J, \qquad
\liminf_N N^{-1}\log\mathbb P\bigl((z^N, x^N, u^N) \in \mathcal O\bigr)
  \ge -\inf_{\mathcal O}\mathcal J.$$

The two bounds are stated through probabilities rather than logarithms: for every lower bound $b$
of $\mathcal J$ on $\mathcal A$ and every $\varepsilon > 0$, eventually
$\mathbb P(\mathcal A) \le e^{-N(b - \varepsilon)}$; and for every path of $\mathcal O$ with
rate $J$ and every $\varepsilon > 0$, eventually
$\mathbb P(\mathcal O) \ge e^{-N(J + \varepsilon)}$. This keeps the conventions $+\infty$ for
the infimum over the empty set and $\log 0 = -\infty$, which Lean's `Real.log 0 = 0` would otherwise
destroy.

The source's Theorem 1.1 also asserts that $\mathcal J$ is lower semicontinuous with compact level
sets. That is not asserted here. It could be stated for the function that takes the value given by
`IsRateFunction`, and $+\infty$ at a path where that predicate has no witness.

Source: G. Barbet, J. MacLaurin and M. Silverstein, "Large deviations of piecewise-deterministic
Markov processes with application to stochastic calcium waves", arXiv:2406.12493, Section 1
(model, (10)–(16) and the Poisson time change) and Theorem 1.1 with the rate function of
Section 1.1. -/
public theorem_wanted pdmp_large_deviations
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Fin M → Fin d → ℤ) (lam : (Fin d → ℝ) → (Fin m → ℝ) → Fin M → ℝ)
    (A : (Fin m → ℝ) → (Fin d → ℝ) → Fin m → ℝ) (K C : ℝ) (hK : 0 < K)
    (hlam_nonneg : ∀ x u α, 0 ≤ lam x u α) (hlam_bdd : ∀ x u α, lam x u α ≤ K)
    (hA_bdd : ∀ u x, ‖A u x‖ ≤ K * (1 + ‖u‖))
    (hA_lip : ∀ u x u' x', ‖A u x - A u' x'‖ ≤ C * (‖u - u'‖ + ‖x - x'‖))
    (hlam_lip : ∀ x u x' u' α, |lam x u α - lam x' u' α| ≤ C * (‖u - u'‖ + ‖x - x'‖))
    (uhat0 : Fin m → ℝ) (xhat0 : Fin d → ℝ) (xhat : ℕ → Fin d → ℝ)
    (hxhat : Filter.Tendsto xhat Filter.atTop (nhds xhat0))
    (hlam_nonneg_state : ∀ (N : ℕ) xv uv α, 0 < N → (∀ i, 0 ≤ xv i) →
      (∀ i, ∃ k : ℤ, xv i = xhat N i + (k : ℝ) / N) →
      (∃ i, xv i + (ξ α i : ℝ) / N < 0) → lam xv uv α = 0)
    (z : ℕ → Ω → Fin M → ℝ → ℝ) (x : ℕ → Ω → ℝ → Fin d → ℝ) (u : ℕ → Ω → ℝ → Fin m → ℝ)
    (hpath : ∀ N ω, IsPath ξ A uhat0 (z N ω) (x N ω) (u N ω))
    (hinit : ∀ N ω, x N ω 0 = xhat N)
    (Y : ℕ → Ω → Fin M → ℝ → ℝ)
    (htimechange : ∀ N ω α t, 0 < N → 0 ≤ t →
      z N ω α t = (N : ℝ)⁻¹ * Y N ω α ((N : ℝ) * ∫ s in Ioc (0 : ℝ) t, lam (x N ω s) (u N ω s) α))
    (hY_start : ∀ N ω α, Y N ω α 0 = 0)
    (hY_cadlag : ∀ N α, ∀ᵐ ω ∂P,
      (∀ t ≥ (0 : ℝ), ContinuousWithinAt (Y N ω α) (Ici t) t) ∧
        ∀ t > (0 : ℝ), ∃ L, Filter.Tendsto (Y N ω α) (nhdsWithin t (Iio t)) (nhds L))
    (hY_poisson : ∀ (N : ℕ) α (s t : ℝ), 0 ≤ s → s ≤ t →
      P.map (fun ω => Y N ω α t - Y N ω α s) =
        (poissonMeasure (Real.toNNReal (t - s))).map fun k : ℕ => (k : ℝ))
    (hY_indep_reactions : ∀ N, iIndepFun (fun (α : Fin M) (ω : Ω) => Y N ω α) P)
    (hY_indep_increments : ∀ (N n : ℕ) α (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → StrictMono t →
      iIndepFun (fun (i : Fin n) (ω : Ω) => Y N ω α (t i.succ) - Y N ω α (t i.castSucc)) P)
    (𝒜 𝒪 : Set ((Fin M → ℝ → ℝ) × (ℝ → Fin d → ℝ) × (ℝ → Fin m → ℝ)))
    (hsub : ∀ p ∈ 𝒜 ∪ 𝒪, IsPath ξ A uhat0 p.1 p.2.1 p.2.2)
    (hclosed : ∀ p, IsPath ξ A uhat0 p.1 p.2.1 p.2.2 →
      (∀ ε > 0, ∃ q ∈ 𝒜, pathDist (p.1, p.2.1) (q.1, q.2.1) < ε) → p ∈ 𝒜)
    (hopen : ∀ p ∈ 𝒪, ∃ ε > 0, ∀ q, IsPath ξ A uhat0 q.1 q.2.1 q.2.2 →
      pathDist (p.1, p.2.1) (q.1, q.2.1) < ε → q ∈ 𝒪)
    (hrates : ∀ T > (0 : ℝ), ∃ ε > 0, ∀ p ∈ 𝒜 ∪ 𝒪, ∀ α, ∀ s ∈ Icc 0 T,
      ε ≤ lam (p.2.1 s) (p.2.2 s) α)
    (hmeas : ∀ N, MeasurableSet {ω | (z N ω, x N ω, u N ω) ∈ 𝒜} ∧
      MeasurableSet {ω | (z N ω, x N ω, u N ω) ∈ 𝒪}) :
    (∀ b : ℝ, (∀ p ∈ 𝒜, ∀ J, IsRateFunction lam xhat0 p.1 p.2.1 p.2.2 J → b ≤ J) →
      ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
        (P {ω | (z N ω, x N ω, u N ω) ∈ 𝒜}).toReal ≤ Real.exp (-((N : ℝ) * (b - ε)))) ∧
    ∀ p ∈ 𝒪, ∀ J, IsRateFunction lam xhat0 p.1 p.2.1 p.2.2 J →
      ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
        Real.exp (-((N : ℝ) * (J + ε))) ≤ (P {ω | (z N ω, x N ω, u N ω) ∈ 𝒪}).toReal

/-- **Reduced Lagrangian of a two-state channel.** For $N$ channels switching from open to closed
at a strictly positive aggregate rate per unit size $\lambda_1(x, u)$ and from closed to open at a
strictly positive aggregate rate per unit size $\lambda_2(x, u)$, with $x$ the open
fraction, so that the reaction vectors are $-1$ and $+1$, the rate function contracted to the
concentration is
$$\hat L(\dot x, x, u) = \ell\Bigl(\frac{\dot z_1}{\lambda_1}\Bigr)\lambda_1 +
  \ell\Bigl(\frac{\dot x + \dot z_1}{\lambda_2}\Bigr)\lambda_2,$$
where $\dot z_1 \ge 0$ is the root of $\dot z_1(\dot x + \dot z_1) = \lambda_1\lambda_2$, and
$\hat L$ is convex in $\dot x$.

Source: G. Barbet, J. MacLaurin and M. Silverstein, "Large deviations of piecewise-deterministic
Markov processes with application to stochastic calcium waves", arXiv:2406.12493, Section 2
(the contracted rate function) and Lemmas 3.1–3.3. -/
public theorem_wanted two_state_channel_lagrangian (l₁ l₂ : ℝ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    ∃ Lhat : ℝ → ℝ,
      (∀ xdot : ℝ, ∃ zdot1 ≥ (0 : ℝ), zdot1 * (xdot + zdot1) = l₁ * l₂ ∧ 0 ≤ xdot + zdot1 ∧
        Lhat xdot = InformationTheory.klFun (zdot1 / l₁) * l₁ +
          InformationTheory.klFun ((xdot + zdot1) / l₂) * l₂) ∧
      ConvexOn ℝ univ Lhat

end WantedExt.Biology.Dynamics.PDMPLargeDeviationsWanted

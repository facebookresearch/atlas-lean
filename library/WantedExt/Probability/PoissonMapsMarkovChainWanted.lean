/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StationaryPath
public import MathlibExt.Probability.Process.PoissonRandomMeasure

/-!
# Poisson construction of finite Markov chains by random maps

The repository page states that applying the maps of a finite set, at the points of a Poisson
random measure on pairs of a map and a time, to an independent initial state gives a
time-homogeneous Markov chain with right-continuous, piecewise constant paths, whose rate
matrix acts by $Qf(x) = \sum_m r_m (f(m(x)) - f(x))$ and whose path law is the finite-chain
path law.
This module states the result; its proof is wanted.

## Main statement

* `WantedExt.Probability.PoissonMaps.markovChain_of_poissonMaps`: the Poisson construction of a
  finite continuous-time Markov chain by random maps.

## References

* [J. M. Swart, *A Course in Interacting Particle Systems*][swart2017course] (§2.1, Lemma 2.2;
  §2.2, (2.3)–(2.5) and p. 31; §2.3, (2.7)–(2.11), Proposition 2.5) (not read; unverified)
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace WantedExt.Probability.PoissonMaps

/-- **Poisson construction of finite Markov chains by random maps.** Let $S$ be a nonempty
finite set with the discrete σ-algebra, let $\mathcal M$ be a set of maps from $S$ to itself, and
give each $m \in \mathcal M$ a rate $r_m \ge 0$. Take a Poisson random measure $N$ on
$\mathcal M \times \mathbb{R}$ with intensity

$$
\rho(\{m\} \times B) = r_m \operatorname{Leb}(B)
$$

for bounded Borel sets $B \subseteq \mathbb{R}$, and an independent initial state $X_0$ with law
$\pi$ on $S$. For $t \ge 0$, on the almost sure event, stated below, where the event times are
distinct and every bounded time interval holds finitely many of them, let $m_1, \ldots, m_k$ be
the maps at the events in $(0, t]$, in increasing order of time, and set
$X_t = (m_k \circ \cdots \circ m_1)(X_0)$, the empty composition being the identity; a map may
fix the current state.

The repository page states that almost surely the event times are distinct and every bounded
time interval contains only finitely many events, and that if all rates vanish (in particular if
$\mathcal M$ is empty), the path is almost surely constant. It states that $X$ is a
time-homogeneous Markov chain with right-continuous, piecewise constant paths, that its rate
matrix $Q$ acts on every $f : S \to \mathbb{R}$ by

$$
Qf(x) = \sum_{m \in \mathcal M} r_m \bigl(f(m(x)) - f(x)\bigr),
$$

and that its law on $S^{[0, \infty)}$ with the coordinate σ-algebra is the finite-chain path law
with initial distribution $\pi$ and transition matrices $P_t = e^{tQ}$; in particular, for
$0 = t_0 < t_1 < \cdots < t_n$ and $x_0, \ldots, x_n \in S$,

$$
\mathbb{P}(X_{t_i} = x_i \text{ for } 0 \le i \le n)
  = \pi(x_0) \prod_{i=1}^n P_{t_i - t_{i-1}}(x_{i-1}, x_i).
$$

In the statement below, $\mathcal M$ is a `Finset (S → S)`, which holds every set of maps since
$S$ is finite, and the intensity is any σ-finite measure `ρ` with the displayed values. A process
`X` follows the construction (`Follows X`) when almost surely it starts at $X_0$, stays put on
every interval $(s, t]$ without events, and moves from $X_s$ to $m(X_s)$ across every interval
$(s, t]$ holding exactly one event, at the map $m$; on the event where the event times are
distinct and locally finite, this is the composition above. The statement gives such a process
and the page's properties for every one of them. Right-continuous, piecewise constant paths are
paths that are constant on some $[t, t + \varepsilon)$ for every $t$ and on some
$(t - \varepsilon, t)$ for every $t > 0$. The rate matrix is `Q` with `IsRateMatrix Q`, the
finite-chain path law is `ctmcPathMeasure`, $P_t$ is `ctmcTransition Q t`, and the Markov
property is the displayed formula for the finite-dimensional distributions.

Source: as stated on the repository page
`graph/roadmap/Probability/markov-chains/finite-continuous-time-markov-chains/`
`poisson-maps-for-finite-markov-chains.md`, which credits [J. M. Swart, *A Course in Interacting
Particle Systems*][swart2017course], §2.1, Lemma 2.2 (simplicity), §2.2, (2.3)–(2.5) and the
uniqueness statement on p. 31 (path law), and §2.3, (2.7)–(2.11), Proposition 2.5 (composition
and generator) (not read; unverified). -/
theorem_wanted markovChain_of_poissonMaps {S Ω : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝓜 : Finset (S → S)) (r : 𝓜 → ℝ≥0) (ρ : Measure (𝓜 × ℝ))
    [SigmaFinite ρ]
    (hρ : ∀ (m : 𝓜) (B : Set ℝ), MeasurableSet B → Bornology.IsBounded B →
      ρ ({m} ×ˢ B) = r m * volume B)
    (N : Ω → Measure (𝓜 × ℝ)) (hN : (IsPoissonRandomMeasure.{_, _, 0} ρ P).val N)
    (X₀ : Ω → S) (hX₀ : Measurable X₀) (π : S → ℝ) (hπ : ∀ x, P.real (X₀ ⁻¹' {x}) = π x)
    (hind : IndepFun N X₀ P) :
    let Follows : (ℝ≥0 → Ω → S) → Prop := fun X ↦ ∀ᵐ ω ∂P,
      X 0 ω = X₀ ω ∧
      (∀ s t : ℝ≥0, s ≤ t → N ω (Set.univ ×ˢ Set.Ioc (s : ℝ) t) = 0 → X t ω = X s ω) ∧
      ∀ (s t : ℝ≥0) (m : 𝓜), s ≤ t → N ω (Set.univ ×ˢ Set.Ioc (s : ℝ) t) = 1 →
        N ω ({m} ×ˢ Set.Ioc (s : ℝ) t) = 1 → X t ω = m.1 (X s ω)
    (∀ᵐ ω ∂P, (∀ u : ℝ, N ω (Set.univ ×ˢ {u}) ≤ 1) ∧
      ∀ a b : ℝ, N ω (Set.univ ×ˢ Set.Icc a b) < ∞) ∧
    (∃ X, Follows X) ∧ ∀ X, Follows X →
      ((∀ m, r m = 0) → ∀ᵐ ω ∂P, ∀ t, X t ω = X₀ ω) ∧
      (∀ᵐ ω ∂P, ∀ t, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s, t ≤ s → s < t + ε → X s ω = X t ω) ∧
      (∀ᵐ ω ∂P, ∀ t, 0 < t → ∃ ε : ℝ≥0, 0 < ε ∧ ∃ x, ∀ s, s < t → t < s + ε → X s ω = x) ∧
      ∃ Q : Matrix S S ℝ,
        (∀ (f : S → ℝ) (x : S), (Q *ᵥ f) x = ∑ m, (r m : ℝ) * (f (m.1 x) - f x)) ∧
        ∃ hQ : IsRateMatrix Q, P.map (fun ω t ↦ X t ω) = ctmcPathMeasure hQ π ∧
          ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (x : Fin (n + 1) → S), t 0 = 0 → StrictMono t →
            P.real {ω | ∀ i, X (t i) ω = x i} =
              π (x 0) * ∏ i : Fin n,
                ctmcTransition Q (t i.succ - t i.castSucc) (x i.castSucc) (x i.succ)

end WantedExt.Probability.PoissonMaps

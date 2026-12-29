/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Markov chain approximation of optimal harvesting and stocking under regime switching

A population $X(t) \ge 0$ in a random environment $\alpha(t)$, a continuous-time Markov chain on
$\{0, \dots, m_0 - 1\}$ with generator $Q$, is harvested ($U > 0$) or stocked ($U < 0$) at rate
$U(t) \in \mathcal U$: $dX = (b(X, \alpha) - U)\,dt + \sigma(X, \alpha)\,dW$. With discount rate
$\delta > 0$ and price-cost function $p$, Hening, Tran and Ungureanu approximate the value
$V(x, \alpha) = \sup_U E \int_0^\infty e^{-\delta s} p(X(s), \alpha(s), U(s))\,ds$ by the values
$V^h$ of controlled Markov chains on the grid $h \mathbb{Z}_{\ge 0}$, built from the transition
probabilities (A.2) of the source, and prove $V^h(x, \alpha) \to V(x, \alpha)$ as $h \to 0$
(Theorem 2.4), together with the local consistency of the chains (Lemma A.1).

The value $V$ is the source's relaxed-control value in weak form (`valueFunction`): the supremum
of the payoff over all probability spaces carrying a solution of the controlled martingale problem
of the switching diffusion. The chain is encoded on integer grid indices, with histories of
states as lists (`pathWeight`, `chainPayoff`, `chainValue`).

## References

* A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal environmental
  fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology* 84 (2022),
  41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.RegimeSwitchingHarvestingWanted

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

variable {m₀ : ℕ}

/-! ### The controlled switching diffusion -/

/-- A generator of a continuous-time Markov chain on $\{0, \dots, m_0 - 1\}$: the matrix
$Q = (q_{kl})$ has nonnegative off-diagonal entries $q_{kl} \ge 0$ ($k \ne l$) and zero row sums
$\sum_l q_{kl} = 0$. -/
def IsGenerator (Q : Matrix (Fin m₀) (Fin m₀) ℝ) : Prop :=
  (∀ k l, k ≠ l → 0 ≤ Q k l) ∧ ∀ k, ∑ l, Q k l = 0

/-- An irreducible generator: a generator (`IsGenerator`) such that every state $l$ can be reached
from every other state $k$ through a chain $k = k_0, k_1, \dots, k_n = l$ with
$q_{k_i k_{i+1}} > 0$. -/
def IsIrreducibleGenerator (Q : Matrix (Fin m₀) (Fin m₀) ℝ) : Prop :=
  IsGenerator Q ∧ ∀ k l, k ≠ l → Relation.TransGen (fun i j => 0 < Q i j) k l

/-- The generator of the controlled switching diffusion under control value $u$, applied to a
function $\varphi$ of the population size and the regime:
$$\mathcal L^u \varphi(x, k) = (b(x, k) - u)\,\partial_x \varphi(x, k) +
\tfrac12 \sigma(x, k)^2\,\partial_x^2 \varphi(x, k) + \sum_l q_{kl}\,\varphi(x, l).$$

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Section 2, (2.8). -/
noncomputable def generator (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ)
    (φ : ℝ → Fin m₀ → ℝ) (x : ℝ) (k : Fin m₀) (u : ℝ) : ℝ :=
  (b x k - u) * deriv (fun y => φ y k) x +
    σ x k ^ 2 / 2 * iteratedDeriv 2 (fun y => φ y k) x + ∑ l, Q k l * φ x l

/-- A candidate controlled process: a probability space $(\Omega, P)$ with a filtration
$\mathcal F$, a population process $X$, a regime process $\alpha$ and a relaxed control $m$, which
assigns to each time $t$ and outcome $\omega$ a measure $m_t(\omega)$ on the control values. -/
structure ControlSetup (m₀ : ℕ) where
  /-- The sample space. -/
  Ω : Type
  /-- The σ-algebra of the sample space. -/
  [measurableSpace : MeasurableSpace Ω]
  /-- The probability measure. -/
  P : Measure Ω
  [isProbabilityMeasure : IsProbabilityMeasure P]
  /-- The filtration. -/
  F : Filtration ℝ≥0 measurableSpace
  /-- The population size $X(t)$. -/
  X : ℝ≥0 → Ω → ℝ
  /-- The regime $\alpha(t)$. -/
  α : ℝ≥0 → Ω → Fin m₀
  /-- The relaxed control: the measure $m_t$ on the control values at time $t$. -/
  m : ℝ≥0 → Ω → Measure ℝ

attribute [instance] ControlSetup.measurableSpace ControlSetup.isProbabilityMeasure

/-- A relaxed (weak) solution of the controlled switching diffusion with controls in
$\mathcal U$, started at $(x, k)$:

* $X(0) = x$ and $\alpha(0) = k$ almost surely;
* $X$ and $\alpha$ are adapted, $X$ has continuous paths and $\alpha$ right-continuous paths;
* each $m_t(\omega)$ is a probability measure carried by $\mathcal U$, and
  $(t, \omega) \mapsto m_t(\omega)(A)$ is progressively measurable for every Borel set $A$;
* for every $\varphi$ such that each $\varphi(\cdot, l)$ is twice continuously differentiable with
  compact support, the process
  $\varphi(X(t), \alpha(t)) - \varphi(X(0), \alpha(0)) -
  \int_0^t \int \mathcal L^u \varphi(X(s), \alpha(s))\,m_s(du)\,ds$ is a martingale, where
  $\mathcal L^u$ is the generator of `generator`.

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Section 2, (2.3), and Appendix C, Definition C.1 (relaxed controls). -/
def IsRelaxedSolution (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ) (U : Set ℝ)
    (x : ℝ) (k : Fin m₀) (S : ControlSetup m₀) : Prop :=
  (∀ᵐ ω ∂S.P, S.X 0 ω = x ∧ S.α 0 ω = k) ∧ Adapted S.F S.X ∧ Adapted S.F S.α ∧
    (∀ ω, Continuous fun t => S.X t ω) ∧
    (∀ ω t, ContinuousWithinAt (fun s => S.α s ω) (Ici t) t) ∧
    (∀ t ω, IsProbabilityMeasure (S.m t ω) ∧ S.m t ω Uᶜ = 0) ∧
    (∀ A, MeasurableSet A → IsProgressive S.F fun t ω => (S.m t ω A).toReal) ∧
    ∀ φ : ℝ → Fin m₀ → ℝ,
      (∀ l, ContDiff ℝ 2 (fun y => φ y l) ∧ HasCompactSupport (fun y => φ y l)) →
      Martingale (fun t ω => φ (S.X t ω) (S.α t ω) - φ (S.X 0 ω) (S.α 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          ∫ u, generator b σ Q φ (S.X s.toNNReal ω) (S.α s.toNNReal ω) u ∂(S.m s.toNNReal ω))
        S.F S.P

/-- The discounted payoff $E \int_0^\infty e^{-\delta s} \int p(X(s), \alpha(s), u)\,m_s(du)\,ds$
of a controlled process.

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Section 2, (2.7), and Appendix C. -/
noncomputable def payoff (δ : ℝ) (p : ℝ → Fin m₀ → ℝ → ℝ) (S : ControlSetup m₀) : ℝ :=
  ∫ ω, (∫ s in Ioi (0 : ℝ), Real.exp (-(δ * s)) *
    ∫ u, p (S.X s.toNNReal ω) (S.α s.toNNReal ω) u ∂(S.m s.toNNReal ω)) ∂S.P

/-- The value function $V(x, k)$: the supremum of the payoff (`payoff`) over all relaxed solutions
of the controlled switching diffusion with controls in $\mathcal U$ started at $(x, k)$
(`IsRelaxedSolution`) whose population stays nonnegative, $X(t) \ge 0$ for all $t$ almost surely.
The supremum ranges over all probability spaces (the weak formulation).

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Section 2, (2.6), and Appendix C (its rewriting over relaxed controls). -/
noncomputable def valueFunction (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ)
    (U : Set ℝ) (δ : ℝ) (p : ℝ → Fin m₀ → ℝ → ℝ) (x : ℝ) (k : Fin m₀) : ℝ :=
  sSup {v | ∃ S : ControlSetup m₀, IsRelaxedSolution b σ Q U x k S ∧
    (∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.X t ω) ∧ payoff δ p S = v}

/-! ### The approximating Markov chains -/

/-- The normalization $Q_h(x, k, u) = \sigma(x, k)^2 + h\,|b(x, k) - u| - h^2 q_{kk} + h$ of the
transition probabilities (A.2).

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Appendix A.1, (A.2). -/
noncomputable def normalizer (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ)
    (h x : ℝ) (k : Fin m₀) (u : ℝ) : ℝ :=
  σ x k ^ 2 + h * |b x k - u| - h ^ 2 * Q k k + h

/-- The interpolation interval $\Delta t^h(x, k, u) = h^2 / Q_h(x, k, u)$.

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Appendix A.1, (A.2). -/
noncomputable def interpInterval (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ)
    (h x : ℝ) (k : Fin m₀) (u : ℝ) : ℝ :=
  h ^ 2 / normalizer b σ Q h x k u

/-- The transition probabilities (A.2) of the approximating chain from state $(x, k)$ under
control value $u$ to the state $(x + d\,h, l)$, with $Q_h$ the normalization of `normalizer`:
$\bigl(\sigma(x, k)^2/2 + (b(x, k) - u)^+ h\bigr)/Q_h$ for $(d, l) = (1, k)$,
$\bigl(\sigma(x, k)^2/2 + (b(x, k) - u)^- h\bigr)/Q_h$ for $(d, l) = (-1, k)$, $h / Q_h$ for
$(d, l) = (0, k)$, $h^2 q_{kl} / Q_h$ for $d = 0$ and $l \ne k$, and $0$ otherwise, where
$r^+ = \max(r, 0)$ and $r^- = \max(-r, 0)$.

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Appendix A.1, (A.2). -/
noncomputable def transProb (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ)
    (h x : ℝ) (k : Fin m₀) (u : ℝ) (d : ℤ) (l : Fin m₀) : ℝ :=
  if l = k then
    (if d = 1 then σ x k ^ 2 / 2 + max (b x k - u) 0 * h
      else if d = -1 then σ x k ^ 2 / 2 + max (-(b x k - u)) 0 * h
      else if d = 0 then h else 0) / normalizer b σ Q h x k u
  else if d = 0 then h ^ 2 * Q k l / normalizer b σ Q h x k u else 0

/-- The probability of a history of the chain on the grid $h\mathbb{Z}$ under the policy $g$. A
history is a list of states $(j, k)$, the grid index $j$ standing for the population size $j h$,
newest state first; the policy $g$ chooses the control value from the whole history. The
probability of the one-state history is $1$, and each further state $(j', l)$ after a history ending
in $(j, k)$ multiplies it by the transition probability (`transProb`) from $(j h, k)$ under
$g$ of that history to $(j h + (j' - j) h, l)$. The empty history has probability $0$.

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Section 2.1 (admissible control sequences). -/
noncomputable def pathWeight (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ) (h : ℝ)
    (g : List (ℤ × Fin m₀) → ℝ) : List (ℤ × Fin m₀) → ℝ
  | [] => 0
  | [_] => 1
  | s' :: s :: rest => pathWeight b σ Q h g (s :: rest) *
      transProb b σ Q h (s.1 * h) s.2 (g (s :: rest)) (s'.1 - s.1) s'.2

/-- The interpolated time $t^h_n$ of a history: the sum of the interpolation intervals
(`interpInterval`) of its transitions, each at the state and control value from which it is made.

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Section 2.1. -/
noncomputable def elapsed (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ) (h : ℝ)
    (g : List (ℤ × Fin m₀) → ℝ) : List (ℤ × Fin m₀) → ℝ
  | [] => 0
  | [_] => 0
  | _ :: s :: rest => elapsed b σ Q h g (s :: rest) +
      interpInterval b σ Q h (s.1 * h) s.2 (g (s :: rest))

/-- The payoff of the chain started at $(j_0 h, k_0)$ under the policy $g$:
$J^h = E \sum_n e^{-\delta t^h_n} p(X^h_n, \alpha^h_n, U^h_n)\,\Delta t^h_n$, written as the sum
over all histories starting at $(j_0, k_0)$ of their probability (`pathWeight`) times
$e^{-\delta t}\,p(x, k, u)\,\Delta t^h(x, k, u)$, where $t$ is the interpolated time of the
history (`elapsed`), $(x, k)$ its newest state and $u$ the control value $g$ chooses after it.

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Section 2.1, (2.9). -/
noncomputable def chainPayoff (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ)
    (δ : ℝ) (p : ℝ → Fin m₀ → ℝ → ℝ) (h : ℝ) (j₀ : ℤ) (k₀ : Fin m₀)
    (g : List (ℤ × Fin m₀) → ℝ) : ℝ :=
  ∑' H : List (ℤ × Fin m₀), if H.getLast? = some (j₀, k₀) then
    (match H.head? with
      | none => 0
      | some s => pathWeight b σ Q h g H * Real.exp (-(δ * elapsed b σ Q h g H)) *
          p (s.1 * h) s.2 (g H) * interpInterval b σ Q h (s.1 * h) s.2 (g H))
    else 0

/-- An admissible policy for the chain started at $(j_0, k_0)$ with controls in $\mathcal U$: it
chooses values in $\mathcal U$, and every history starting at $(j_0, k_0)$ with nonzero
probability (`pathWeight`) stays on the grid $h\mathbb{Z}_{\ge 0}$ (all its grid indices are
nonnegative).

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Section 2.1, conditions (a)–(c). -/
def IsAdmissiblePolicy (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ) (U : Set ℝ)
    (h : ℝ) (j₀ : ℤ) (k₀ : Fin m₀) (g : List (ℤ × Fin m₀) → ℝ) : Prop :=
  (∀ H : List (ℤ × Fin m₀), H ≠ [] → g H ∈ U) ∧
    ∀ H : List (ℤ × Fin m₀), H.getLast? = some (j₀, k₀) → pathWeight b σ Q h g H ≠ 0 →
      ∀ s ∈ H, 0 ≤ s.1

/-- The value $V^h(j_0 h, k_0)$ of the chain: the supremum of its payoff (`chainPayoff`) over the
admissible policies (`IsAdmissiblePolicy`).

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Section 2.1, (2.9). -/
noncomputable def chainValue (b σ : ℝ → Fin m₀ → ℝ) (Q : Matrix (Fin m₀) (Fin m₀) ℝ)
    (U : Set ℝ) (δ : ℝ) (p : ℝ → Fin m₀ → ℝ → ℝ) (h : ℝ) (j₀ : ℤ) (k₀ : Fin m₀) : ℝ :=
  sSup {v | ∃ g, IsAdmissiblePolicy b σ Q U h j₀ k₀ g ∧ chainPayoff b σ Q δ p h j₀ k₀ g = v}

/-! ### Statements -/

/-- **Local consistency of the approximating chains** (Lemma A.1). Let $Q$ be a generator
(`IsGenerator`). For $h > 0$, every population size $x$, regime $k$ and control value $u$, with
$\Delta t = \Delta t^h(x, k, u)$ (`interpInterval`) and $p(d, l)$ the transition probability
(`transProb`) to $(x + d\,h, l)$:

* the $p(d, l)$ are nonnegative, vanish unless $d \in \{-1, 0, 1\}$ and sum to $1$, and
  $0 < \Delta t \le h$;
* the mean increment is $\sum_{d, l} p(d, l)\,d\,h = (b(x, k) - u)\,\Delta t$;
* the probability of switching to a regime $l \ne k$ is $\sum_d p(d, l) = q_{kl}\,\Delta t$, and
  that of keeping the regime $k$ is $\sum_d p(d, k) = 1 + q_{kk}\,\Delta t$.

Moreover, for fixed $x$, $k$ and $u$, the variance $v_h$ of the increment satisfies
$(v_h - \sigma(x, k)^2\,\Delta t^h)/\Delta t^h \to 0$ as $h \to 0^+$. The mean and the switching
probabilities hold exactly; the source states them up to $o(\Delta t)$.

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Appendix A.1, (A.1), (A.2) and Lemma A.1. -/
public theorem_wanted transProb_locallyConsistent (b σ : ℝ → Fin m₀ → ℝ)
    (Q : Matrix (Fin m₀) (Fin m₀) ℝ) (hQ : IsGenerator Q) :
    (∀ h : ℝ, 0 < h → ∀ (x : ℝ) (k : Fin m₀) (u : ℝ),
      (∀ d l, 0 ≤ transProb b σ Q h x k u d l) ∧
      (∀ d l, transProb b σ Q h x k u d l ≠ 0 → d ∈ ({-1, 0, 1} : Finset ℤ)) ∧
      ∑ d ∈ ({-1, 0, 1} : Finset ℤ), ∑ l, transProb b σ Q h x k u d l = 1 ∧
      0 < interpInterval b σ Q h x k u ∧ interpInterval b σ Q h x k u ≤ h ∧
      ∑ d ∈ ({-1, 0, 1} : Finset ℤ), ∑ l, transProb b σ Q h x k u d l * ((d : ℝ) * h) =
        (b x k - u) * interpInterval b σ Q h x k u ∧
      (∀ l, l ≠ k → ∑ d ∈ ({-1, 0, 1} : Finset ℤ), transProb b σ Q h x k u d l =
        Q k l * interpInterval b σ Q h x k u) ∧
      ∑ d ∈ ({-1, 0, 1} : Finset ℤ), transProb b σ Q h x k u d k =
        1 + Q k k * interpInterval b σ Q h x k u) ∧
    ∀ (x : ℝ) (k : Fin m₀) (u : ℝ),
      Tendsto (fun h : ℝ =>
        ((∑ d ∈ ({-1, 0, 1} : Finset ℤ), ∑ l, transProb b σ Q h x k u d l * ((d : ℝ) * h) ^ 2 -
            (∑ d ∈ ({-1, 0, 1} : Finset ℤ), ∑ l,
              transProb b σ Q h x k u d l * ((d : ℝ) * h)) ^ 2) -
          σ x k ^ 2 * interpInterval b σ Q h x k u) / interpInterval b σ Q h x k u)
        (𝓝[>] 0) (𝓝 0)

/-- **Markov chain approximation of optimal harvesting and stocking under regime switching**
(Theorem 2.4). Let $Q$ be an irreducible generator (`IsIrreducibleGenerator`), $\mathcal U$ a
compact set of control values containing $0$, and $\delta > 0$. Assume that for every regime $k$
the drift $b(\cdot, k)$ and the volatility $\sigma(\cdot, k)$ are locally Lipschitz on
$[0, \infty)$ with $b(0, k) = \sigma(0, k) = 0$; that from every $(x, k)$ with $x \ge 0$, and
for every $u \in \mathcal U$ with $u \le 0$, the system under the constant control $u$
($m_t = \delta_u$) has a relaxed solution (`IsRelaxedSolution`) with $X(t) \ge 0$ for all $t$
almost surely, defined for all times; and that the price-cost function $p(\cdot, k, \cdot)$ is
continuous and bounded on $[0, \infty) \times \mathcal U$. Then for every $x \ge 0$ and regime
$k$, the value $V^h(x, k)$ of the approximating chain (`chainValue` at the grid index
$\lfloor x / h \rfloor$) tends to the value $V(x, k)$ (`valueFunction`) as $h \to 0$ through the
mesh sizes $h > 0$ whose grid $h\mathbb{Z}_{\ge 0}$ contains $x$.

Assumption 2.1(a) of the source asks for global solutions of the uncontrolled system $u = 0$ only;
here they are asked for under every constant control $u \le 0$ in $\mathcal U$, that is, also
under stocking.

Source: A. Hening, K. Q. Tran and S. C. Ungureanu, "The effects of random and seasonal
environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology*
84 (2022), 41, https://doi.org/10.1007/s00285-022-01750-2; numbering as in arXiv:2109.13169v2,
Assumption 2.1, Section 2.1, Theorem 2.4 and Theorem C.5. -/
public theorem_wanted chainValue_tendsto_valueFunction (b σ : ℝ → Fin m₀ → ℝ)
    (Q : Matrix (Fin m₀) (Fin m₀) ℝ) (U : Set ℝ) (δ : ℝ) (p : ℝ → Fin m₀ → ℝ → ℝ)
    (hQ : IsIrreducibleGenerator Q) (hU : IsCompact U) (hU₀ : (0 : ℝ) ∈ U) (hδ : 0 < δ)
    (hb : ∀ k, LocallyLipschitzOn (Ici 0) fun x => b x k)
    (hσ : ∀ k, LocallyLipschitzOn (Ici 0) fun x => σ x k)
    (hb₀ : ∀ k, b 0 k = 0) (hσ₀ : ∀ k, σ 0 k = 0)
    (hglobal : ∀ x : ℝ, 0 ≤ x → ∀ k : Fin m₀, ∀ u ∈ U, u ≤ 0 → ∃ S : ControlSetup m₀,
      IsRelaxedSolution b σ Q {u} x k S ∧ ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.X t ω)
    (hpcont : ∀ k, ContinuousOn (fun q : ℝ × ℝ => p q.1 k q.2) (Ici 0 ×ˢ U))
    (hpbdd : ∀ k, ∃ C, ∀ x, 0 ≤ x → ∀ u ∈ U, |p x k u| ≤ C)
    (x : ℝ) (hx : 0 ≤ x) (k : Fin m₀) :
    Tendsto (fun h => chainValue b σ Q U δ p h ⌊x / h⌋ k)
      (𝓝[{h | 0 < h ∧ ∃ j : ℕ, (j : ℝ) * h = x}] 0) (𝓝 (valueFunction b σ Q U δ p x k))

end WantedExt.Biology.Ecology.RegimeSwitchingHarvestingWanted

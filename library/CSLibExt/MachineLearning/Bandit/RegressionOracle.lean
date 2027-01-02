/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-!
# Contextual bandits with online regression oracles

In a contextual bandit the learner sees a context, picks one of the actions and sees the reward
of that action alone. If the mean reward is a member of a known class of functions, a learner can
call a regression oracle on the pairs it has seen. What does such an oracle promise?

* `IsRealizable`: the reward laws are probability measures carried by $[0, 1]$ whose means are a
  member $f^\star$ of the class, the realizability of the contextual bandit with one law for each
  pair.
* `IsRealizableRun`: the realizability of a run of random contexts, actions and rewards, where
  the conditional mean of the reward given the pair of the round is the value of $f^\star$
  there.
* `RegressionOracle`, `oraclePrediction`: an oracle maps the pairs and rewards seen so far to a
  predictor; on a run it gives the predictor $\hat f_t$ of each round.
* `squareLossRegret`, `HasSquareLossRegret`: the square-loss regret of the oracle on a run of $T$
  rounds, and the promise that it is at most a given bound on every run with rewards in
  $[0, 1]$.
* `contextualRegret`: the regret of the learner, the total gap between the largest mean reward of
  the context and the mean reward of the action played.

**Reading.** Realizability ties the rewards to the class; the square-loss regret measures the
oracle against the best member of that class in hindsight, so an oracle with a small one predicts
almost as well as the member generating the rewards.

## Conventions

Rounds are numbered from $0$. The contexts are arbitrary, the adversary choosing them, so a run is
given by its sequences of contexts, actions and rewards. The expectations are Bochner integrals.
The infimum over the class is the infimum in the real numbers, which is $0$ for an empty class.

## References

* D. J. Foster and A. Rakhlin, *Beyond UCB: Optimal and Efficient Contextual Bandits with
  Regression Oracles*, ICML 2020, arXiv:2002.04926, Section 2.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit

open Finset MeasureTheory

universe u v

variable {X A : Type u}

/-- **Realizable contextual bandit.** Let $\mathcal X$ be a set of contexts, $\mathcal A$ a set of
actions, $\nu_{x,a}$ a law of the reward for each context and action, $\mathcal F$ a class of
functions on the pairs and $f^\star$ one function on the pairs. The contextual bandit is
realizable by $f^\star$ in $\mathcal F$ when $f^\star$ belongs to $\mathcal F$, every $\nu_{x,a}$
is a probability measure carried by $[0, 1]$, and the mean reward of each pair is

$$
\mathbb E_{r \sim \nu_{x,a}}[r] = f^\star(x, a) .
$$

Source: D. J. Foster and A. Rakhlin, *Beyond UCB: Optimal and Efficient Contextual Bandits with
Regression Oracles*, ICML 2020, arXiv:2002.04926, Section 2, in substance. -/
structure IsRealizable (𝓕 : Set (X → A → ℝ)) (ν : X → A → Measure ℝ) (fstar : X → A → ℝ) :
    Prop where
  /-- The mean reward function belongs to the class. -/
  mem_class : fstar ∈ 𝓕
  /-- Every reward law is a probability measure. -/
  isProbabilityMeasure (x : X) (a : A) : IsProbabilityMeasure (ν x a)
  /-- Every reward lies in the unit interval almost surely. -/
  ae_mem_Icc (x : X) (a : A) : ∀ᵐ r ∂ν x a, r ∈ Set.Icc (0 : ℝ) 1
  /-- The mean reward of a pair is the value of the mean reward function. -/
  integral_eq (x : X) (a : A) : ∫ r, r ∂ν x a = fstar x a

section Run

variable {Ω : Type v} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]

/-- **Realizable run.** Let $\mathcal X$ be a set of contexts with a measurable structure,
$\mathcal A$ a set of actions with one, $\mu$ a law on an outcome space, and let $x_t$, $a_t$ and
$r_t$ be the context, the action and the reward of each round, as functions of the outcome. The
run is realizable by $f^\star$ in a class $\mathcal F$ when $f^\star$ belongs to $\mathcal F$,
every reward lies in $[0, 1]$ almost surely, and for every round the conditional expectation of
the reward given the pair of the context and the action of that round is

$$
\mathbb E[r_t \mid x_t, a_t] = f^\star(x_t, a_t) \quad \text{almost surely} .
$$

The contexts and the actions may depend on the past in any way, so this covers an adversary choosing
the contexts and a learner choosing the actions. The definition is meant for a probability law $\mu$
and measurable contexts, actions and rewards: the conditional expectation is taken to be $0$ when
the pair $(x_t, a_t)$ is not measurable, when the reward is not integrable or when $\mu$ is not
$\sigma$-finite on the events of the pair.

Source: D. J. Foster and A. Rakhlin, *Beyond UCB: Optimal and Efficient Contextual Bandits with
Regression Oracles*, ICML 2020, arXiv:2002.04926, Section 2, in substance. -/
def IsRealizableRun (𝓕 : Set (X → A → ℝ)) (μ : Measure Ω) (x : ℕ → Ω → X) (a : ℕ → Ω → A)
    (r : ℕ → Ω → ℝ) (fstar : X → A → ℝ) : Prop :=
  fstar ∈ 𝓕 ∧ (∀ t, ∀ᵐ ω ∂μ, r t ω ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ t, μ[r t|MeasurableSpace.comap (fun ω ↦ (x t ω, a t ω)) inferInstance] =ᵐ[μ]
      fun ω ↦ fstar (x t ω) (a t ω)

end Run

/-- **Online regression oracle.** For contexts $\mathcal X$ and actions $\mathcal A$, an online
regression oracle is a map from the list of the pairs and rewards seen so far to a predictor of
the reward of a pair. It is called before each round and sees only the pairs played and the
rewards received.

Source: D. J. Foster and A. Rakhlin, *Beyond UCB: Optimal and Efficient Contextual Bandits with
Regression Oracles*, ICML 2020, arXiv:2002.04926, Section 2, in substance. -/
structure RegressionOracle (X A : Type u) where
  /-- The predictor the oracle outputs after a list of pairs and rewards. -/
  predict : List ((X × A) × ℝ) → X → A → ℝ

/-- **The predictor of a round.** For an online regression oracle and a run with contexts $x_t$,
actions $a_t$ and rewards $r_t$, the predictor of round $t$ is the one the oracle outputs after
the pairs and rewards of the rounds before $t$: it may be used to pick the action of round $t$.

Source: D. J. Foster and A. Rakhlin, *Beyond UCB: Optimal and Efficient Contextual Bandits with
Regression Oracles*, ICML 2020, arXiv:2002.04926, Section 2, in substance. -/
def oraclePrediction (oracle : RegressionOracle X A) (x : ℕ → X) (a : ℕ → A) (r : ℕ → ℝ)
    (t : ℕ) : X → A → ℝ :=
  oracle.predict ((List.range t).map fun s ↦ ((x s, a s), r s))

/-- **Square-loss regret of an oracle.** For an online regression oracle, a class $\mathcal F$ of
functions on the pairs, a run with contexts $x_t$, actions $a_t$ and rewards $r_t$, and a number
$T$ of rounds, the square-loss regret is

$$
\sum_{t < T} \big(\hat f_t(x_t, a_t) - r_t\big)^2 -
  \inf_{f \in \mathcal F} \sum_{t < T} \big(f(x_t, a_t) - r_t\big)^2 ,
$$

the total square loss of the predictors of the oracle minus the least total square loss of a
member of the class in hindsight. The infimum is the infimum in the real numbers: the losses are
nonnegative, so it is their greatest lower bound over a nonempty class, and it is $0$ for an
empty class.

Source: D. J. Foster and A. Rakhlin, *Beyond UCB: Optimal and Efficient Contextual Bandits with
Regression Oracles*, ICML 2020, arXiv:2002.04926, Section 2, in substance. -/
noncomputable def squareLossRegret (oracle : RegressionOracle X A) (𝓕 : Set (X → A → ℝ))
    (x : ℕ → X) (a : ℕ → A) (r : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ range T, (oraclePrediction oracle x a r t (x t) (a t) - r t) ^ 2) -
    ⨅ f : 𝓕, ∑ t ∈ range T, ((f : X → A → ℝ) (x t) (a t) - r t) ^ 2

/-- **A bound on the square-loss regret.** An online regression oracle has square-loss regret at
most $R$ for a class $\mathcal F$ when, for every number $T$ of rounds and every run with contexts
$x_t$, actions $a_t$ and rewards $r_t$ in $[0, 1]$, its square-loss regret over $T$ rounds is at
most $R(T)$. The bound holds for every sequence, the contexts and the rewards included, so it
holds against an adversary.

Source: D. J. Foster and A. Rakhlin, *Beyond UCB: Optimal and Efficient Contextual Bandits with
Regression Oracles*, ICML 2020, arXiv:2002.04926, Section 2, in substance. -/
def HasSquareLossRegret (oracle : RegressionOracle X A) (𝓕 : Set (X → A → ℝ)) (R : ℕ → ℝ) :
    Prop :=
  ∀ (T : ℕ) (x : ℕ → X) (a : ℕ → A) (r : ℕ → ℝ), (∀ t, r t ∈ Set.Icc (0 : ℝ) 1) →
    squareLossRegret oracle 𝓕 x a r T ≤ R T

/-- **Regret of the learner.** For a mean reward function $f^\star$ on the pairs, a run with
contexts $x_t$ and actions $a_t$ and a number $T$ of rounds, the regret of the learner is

$$
\mathrm{Reg}_T = \sum_{t < T} \Big(\sup_{a} f^\star(x_t, a) - f^\star(x_t, a_t)\Big) ,
$$

the total gap between the largest mean reward of the context and the mean reward of the action
played. The supremum is the supremum in the real numbers, a maximum for finitely many actions,
and $0$ when there is no action or when the values $f^\star(x_t, a)$ are not bounded above.

Source: D. J. Foster and A. Rakhlin, *Beyond UCB: Optimal and Efficient Contextual Bandits with
Regression Oracles*, ICML 2020, arXiv:2002.04926, Section 2, in substance. -/
noncomputable def contextualRegret (fstar : X → A → ℝ) (x : ℕ → X) (a : ℕ → A) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, ((⨆ b, fstar (x t) b) - fstar (x t) (a t))

/-- **Realizable mean rewards lie in the unit interval.** If a contextual bandit with reward laws
$\nu_{x,a}$ is realizable by $f^\star$ in a class, then $f^\star(x, a) \in [0, 1]$ for every
context $x$ and action $a$, since the rewards do.

Source: derived here. -/
theorem IsRealizable.mem_Icc {𝓕 : Set (X → A → ℝ)} {ν : X → A → Measure ℝ} {fstar : X → A → ℝ}
    (h : IsRealizable 𝓕 ν fstar) (x : X) (a : A) : fstar x a ∈ Set.Icc (0 : ℝ) 1 := by
  have := h.isProbabilityMeasure x a
  have hae := h.ae_mem_Icc x a
  refine ⟨?_, ?_⟩
  · rw [← h.integral_eq x a]
    exact integral_nonneg_of_ae (hae.mono fun r hr ↦ hr.1)
  · have hle := norm_integral_le_of_norm_le_const (μ := ν x a) (f := fun r : ℝ ↦ r) (C := 1)
      (hae.mono fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hr.1], hr.2⟩)
    rw [probReal_univ, mul_one, Real.norm_eq_abs, h.integral_eq x a] at hle
    exact (le_abs_self _).trans hle

/-- **An oracle whose predictor is one fixed member of the class has nonnegative square-loss
regret.** For a class $\mathcal F$, a member $f_0$ of it and the oracle that outputs $f_0$ after
every list of pairs and rewards, the square-loss regret over every run and every number of rounds
is at least $0$: the loss of that oracle is one of the losses the infimum runs over.

Source: derived here. -/
theorem squareLossRegret_const_nonneg {𝓕 : Set (X → A → ℝ)} {f₀ : X → A → ℝ} (hf₀ : f₀ ∈ 𝓕)
    (x : ℕ → X) (a : ℕ → A) (r : ℕ → ℝ) (T : ℕ) :
    0 ≤ squareLossRegret ⟨fun _ ↦ f₀⟩ 𝓕 x a r T := by
  have hbdd : BddBelow (Set.range fun f : 𝓕 ↦
      ∑ t ∈ range T, ((f : X → A → ℝ) (x t) (a t) - r t) ^ 2) :=
    ⟨0, by rintro - ⟨f, rfl⟩; positivity⟩
  have hle : ⨅ f : 𝓕, ∑ t ∈ range T, ((f : X → A → ℝ) (x t) (a t) - r t) ^ 2 ≤
      ∑ t ∈ range T, (f₀ (x t) (a t) - r t) ^ 2 := ciInf_le hbdd ⟨f₀, hf₀⟩
  simp only [squareLossRegret, oraclePrediction, sub_nonneg]
  exact hle

/-- **The square-loss regret grows with the class.** For an online regression oracle, a nonempty
class $\mathcal F$ inside a class $\mathcal G$, a run and a number of rounds, the square-loss
regret for $\mathcal F$ is at most the one for $\mathcal G$: a larger class has a smaller least
loss in hindsight.

Source: derived here. -/
theorem squareLossRegret_le_of_subset (oracle : RegressionOracle X A) {𝓕 𝓖 : Set (X → A → ℝ)}
    (hsub : 𝓕 ⊆ 𝓖) (hne : 𝓕.Nonempty) (x : ℕ → X) (a : ℕ → A) (r : ℕ → ℝ) (T : ℕ) :
    squareLossRegret oracle 𝓕 x a r T ≤ squareLossRegret oracle 𝓖 x a r T := by
  have hbdd : BddBelow (Set.range fun f : 𝓖 ↦
      ∑ t ∈ range T, ((f : X → A → ℝ) (x t) (a t) - r t) ^ 2) :=
    ⟨0, by rintro - ⟨f, rfl⟩; positivity⟩
  have hnonempty : Nonempty 𝓕 := hne.to_subtype
  have hle : ⨅ f : 𝓖, ∑ t ∈ range T, ((f : X → A → ℝ) (x t) (a t) - r t) ^ 2 ≤
      ⨅ f : 𝓕, ∑ t ∈ range T, ((f : X → A → ℝ) (x t) (a t) - r t) ^ 2 :=
    le_ciInf fun f ↦ ciInf_le hbdd ⟨(f : X → A → ℝ), hsub f.2⟩
  simp only [squareLossRegret]
  linarith

/-- **The regret of the learner is nonnegative.** For finitely many actions, a mean reward
function $f^\star$ and a run with contexts $x_t$ and actions $a_t$, the regret of the learner
over $T$ rounds is at least $0$.

Source: derived here. -/
theorem contextualRegret_nonneg [Finite A] (fstar : X → A → ℝ) (x : ℕ → X)
    (a : ℕ → A) (T : ℕ) : 0 ≤ contextualRegret fstar x a T := by
  have := Fintype.ofFinite A
  refine sum_nonneg fun t _ ↦ sub_nonneg.2 (le_ciSup (f := fun b ↦ fstar (x t) b) ?_ (a t))
  exact Set.Finite.bddAbove (Set.finite_range _)

end Cslib.MachineLearning.Bandit

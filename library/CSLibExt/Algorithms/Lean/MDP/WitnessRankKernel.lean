/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.Prod
public import MathlibExt.LinearAlgebra.Matrix.BoundedFactorizationRank

/-!
# Witness rank of measurable-kernel models of a contextual decision process

A finite-horizon contextual decision process on a general measurable context space, whose models
have their own initial laws and measurable reward and transition probability kernels, and the
witness rank of a finite class of such models (Sun, Jiang, Krishnamurthy, Agarwal and Langford,
COLT 2019, Sections 2.1–2.2, Definition 3, Eqs. (2)–(4), Assumption 2 and Definition 5).

`CSLibExt.Algorithms.Lean.MDP.WitnessRank` states the same notions for models whose contexts have
probability mass functions. Here contexts follow arbitrary measures, tests are measurable
functions, and the rollout recursions are measure expressions, which are probability laws of a
rollout when the policies are measurable.

## Main definitions

* `Model X A`: an initial law and measurable reward and transition kernels.
* `accumulatedRewardLaw`, `contextLaw`, `witnessedLaw`: the rollout measure recursions.
* `IsContextualDecisionProcess level M`: the level, reward and total-reward conditions.
* `optimalValueSteps`, `optimalValue`, `optimalActionValue`, `IsOptimalPolicy`.
* `witnessedMisfit`, `averageBellmanError`, `IsBellmanDominated`, `witnessMatrices`.
* `witnessRank`, `maxWitnessRank`: the stagewise witness rank and its supremum over stages.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.WitnessRank

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-- **Model with measurable kernels.** A model has its own initial law and measurable reward and
transition probability kernels. -/
structure Model (X A : Type*) [MeasurableSpace X] [MeasurableSpace A] where
  init : Measure X
  init_probability : IsProbabilityMeasure init
  reward : Kernel (X × A) ℝ
  reward_markov : IsMarkovKernel reward
  transition : Kernel (X × A) X
  transition_markov : IsMarkovKernel transition

attribute [instance] Model.init_probability Model.reward_markov Model.transition_markov

/-- **Step law of a measurable-kernel model.** The independent reward and next-context law
conditional on a context and action. -/
noncomputable def stepLaw {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (M : Model X A) (x : X) (a : A) : Measure (ℝ × X) :=
  (M.reward.prod M.transition) (x, a)

/-- **Accumulated-reward law of a measurable-kernel model.** The `bind`/`map` measure recursion for
context and accumulated reward after `n` steps of `π`; the rollout probability law when `π` is
measurable. -/
noncomputable def accumulatedRewardLaw {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] (M : Model X A) (π : X → A) : ℕ → Measure (X × ℝ)
  | 0 => M.init.map fun x => (x, (0 : ℝ))
  | n + 1 => (accumulatedRewardLaw M π n).bind fun p =>
      (stepLaw M p.1 (π p.1)).map fun z => (z.2, p.2 + z.1)

/-- **Measurable contextual decision process.** For a horizon `H`, levels $0, \dots, H$ represent
source levels $1, \dots, H + 1$, with level `H` terminal. Levels are measurable, initial mass sits
on level zero, transitions from levels below `H` land on the next level, rewards lie in $[0, 1]$
almost surely, and total reward through `H` is at most one almost surely under every measurable
deterministic policy.
-/
def IsContextualDecisionProcess {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    {H : ℕ} (level : X → Fin (H + 1)) (M : Model X A) : Prop :=
  Measurable (fun x => (level x).val) ∧
  (∀ᵐ x ∂M.init, (level x).val = 0) ∧
  (∀ x a, (level x).val < H →
    ∀ᵐ x' ∂M.transition (x, a), (level x').val = (level x).val + 1) ∧
  (∀ x a, ∀ᵐ r ∂M.reward (x, a), r ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ π : X → A, Measurable π → ∀ᵐ z ∂accumulatedRewardLaw M π H, z.2 ≤ 1)

/-- **Optimal value after finitely many steps in a measurable-kernel model.** Finite-horizon dynamic
programming within a model, with zero terminal value: $V_0 = 0$ and, for each $n$ and each context
$x$, $V_{n+1}(x) = \max_a (E[r] + E[V_n(x')])$ over actions $a$ in the finite nonempty action set,
with $r \sim R(x, a)$ and $x' \sim P(x, a)$. -/
noncomputable def optimalValueSteps {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] (M : Model X A) : ℕ → X → ℝ
  | 0, _ => 0
  | n + 1, x => Finset.univ.sup' Finset.univ_nonempty fun a =>
      (∫ r, r ∂M.reward (x, a)) + ∫ x', optimalValueSteps M n x' ∂M.transition (x, a)

/-- **Optimal value in a measurable-kernel model.** Optimal value at a context, independent of the
model's initial distribution. -/
noncomputable def optimalValue {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (M : Model X A) (x : X) : ℝ :=
  optimalValueSteps M (H - (level x).val) x

/-- **Optimal action value in a measurable-kernel model.** Optimal action value, with zero value at
terminal contexts: $Q(x, a) = E[r] + E[V_{H-h-1}(x')]$ for an action `a` at a context `x` of level
$h$ below the horizon `H`, with $r \sim R(x, a)$, $x' \sim P(x, a)$ and $V_n$ the optimal value
after $n$ steps. -/
noncomputable def optimalActionValue {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (M : Model X A) (x : X) (a : A) : ℝ :=
  if (level x).val = H then 0 else
    (∫ r, r ∂M.reward (x, a)) +
      ∫ x', optimalValueSteps M (H - (level x).val - 1) x' ∂M.transition (x, a)

/-- **Optimal policy of a measurable-kernel model.** A measurable policy selects an optimal action
at every context in its own model. -/
def IsOptimalPolicy {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (M : Model X A) (π : X → A) : Prop :=
  Measurable π ∧ ∀ x, optimalActionValue level M x (π x) = optimalValue level M x

/-- **Context law of a measurable-kernel model.** The `bind` measure recursion for context
visitation in `Mstar` under `π`; the visitation probability law when `π` is measurable. Visitation
is always generated in the true environment. -/
noncomputable def contextLaw {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (Mstar : Model X A) (π : X → A) : ℕ → Measure X
  | 0 => Mstar.init
  | n + 1 => (contextLaw Mstar π n).bind fun x => Mstar.transition (x, π x)

/-- **Witnessed law of a measurable-kernel model.** The `bind`/`map` measure expression sharing true
visitation under `π` and actions under `π'`, with conditionals `M`; the joint probability law when
`π` and `π'` are measurable. -/
noncomputable def witnessedLaw {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (Mstar : Model X A) (π π' : X → A) (M : Model X A) (h : ℕ) :
    Measure (X × A × ℝ × X) :=
  (contextLaw Mstar π h).bind fun x =>
    (stepLaw M x (π' x)).map fun z => (x, π' x, z.1, z.2)

/-- **Witnessed misfit of a measurable-kernel model.** The extended-real supremum over one common
test $f$ in the test class $\mathcal{F}$ of its candidate joint integral minus its true joint
integral, not of either expectation alone; an unbounded supremum is allowed, and the empty class
gives $\bot$, so this signed supremum is not an integral probability metric for arbitrary classes.
-/
noncomputable def witnessedMisfit {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (Mstar : Model X A) (π π' : X → A) (M' : Model X A) (h : ℕ)
    (𝓕 : Set (X × A × ℝ × X → ℝ)) : EReal :=
  ⨆ f ∈ 𝓕,
    ((∫ z, f z ∂witnessedLaw Mstar π π' M' h) -
      ∫ z, f z ∂witnessedLaw Mstar π π' Mstar h : ℝ)

/-- **Average Bellman error of a measurable-kernel model.** For a candidate model $M'$ with optimal
action value $Q_{M'}$, the expectation of $Q_{M'}(x, a) - r - Q_{M'}(y, \pi'(y))$ over the context
$x$, action $a$, reward $r$ and next context $y$ of the true environment, rolling in with `π` and
acting with the supplied `π'`. -/
noncomputable def averageBellmanError {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (π π' : X → A) (M' : Model X A) (h : ℕ) : ℝ :=
  ∫ z, optimalActionValue level M' z.1 z.2.1 - z.2.2.1 -
    optimalActionValue level M' z.2.2.2 (π' z.2.2.2)
    ∂witnessedLaw Mstar π π' Mstar h

/-- **Bellman domination for measurable-kernel models.** Assumption 2: a finite symmetric measurable
test class, bounded by two, dominates Bellman error. -/
def IsBellmanDominated {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A) (𝓜 : Finset (Model X A))
    (𝓕 : Set (X × A × ℝ × X → ℝ)) : Prop :=
  𝓕.Finite ∧
  (∀ f ∈ 𝓕, -f ∈ 𝓕) ∧
  (∀ f ∈ 𝓕, Measurable f ∧ ∀ z, |f z| ≤ 2) ∧
  ∀ (h : Fin H) (M M' : 𝓜),
    (averageBellmanError level Mstar (pol M) (pol M') M' h : EReal) ≤
      witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕

/-- **Witness matrices of a measurable-kernel model class.** Matrices between the scaled Bellman
errors and the witnessed misfits, entry by entry. -/
def witnessMatrices {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A) (𝓜 : Finset (Model X A))
    (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ : ℝ) (h : Fin H) : Set (Matrix 𝓜 𝓜 ℝ) :=
  {B | ∀ M M' : 𝓜,
    κ * averageBellmanError level Mstar (pol M) (pol M') M' h ≤ B M M' ∧
      (B M M' : EReal) ≤ witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕}

/-- **Witness rank of a measurable-kernel model class.** Stagewise witness rank: for a bound `β`,
the extended-natural infimum of the `β`-bounded factorization ranks over the admissible matrices
(bounded, not ordinary, ranks: $[2]$ has ordinary rank $1$ but bounded factorization rank $\infty$
at $\beta = 1$). -/
noncomputable def witnessRank {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A) (𝓜 : Finset (Model X A))
    (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ) (h : Fin H) : ℕ∞ :=
  ⨅ B ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h, B.boundedFactorizationRank β

/-- **Maximal witness rank of a measurable-kernel model class.** Supremum of the stagewise witness
rank over the finite horizon (zero for an empty horizon). -/
noncomputable def maxWitnessRank {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A) (𝓜 : Finset (Model X A))
    (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ) : ℕ∞ :=
  ⨆ h : Fin H, witnessRank level Mstar pol 𝓜 𝓕 κ β h

end Cslib.Algorithms.Lean.MarkovDecision.WitnessRank

end

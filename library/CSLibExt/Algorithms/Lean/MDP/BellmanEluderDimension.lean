/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.WitnessRank
import Mathlib.Tactic

/-!
# The Bellman eluder dimension

The eluder dimension of a class of functions counts how long a sequence of points can be while
each point is hard to predict from its predecessors. Replacing points by distributions and
functions by Bellman residuals gives a complexity measure of a decision process and a class of
value functions.

* `DistIndependent`: a distribution $\nu$ is $\varepsilon$-independent of distributions
  $\mu_1, \dots, \mu_n$ with respect to a class $\mathcal G$ when one $g \in \mathcal G$ has
  $\sqrt{\sum_{i} (\mathbb E_{\mu_i} g)^2} \le \varepsilon$ and
  $|\mathbb E_\nu g| > \varepsilon$.
* `DistAdmissible`, `distEluderDimension`: the distributional eluder dimension
  $\dim_{\mathrm{DE}}(\mathcal G, \Pi, \varepsilon)$, the supremum of the lengths of the sequences
  of distributions of $\Pi$ in which each term is $\varepsilon'$-independent of its predecessors,
  for one $\varepsilon' \ge \varepsilon$.
* `bellmanBackup`, `bellmanResiduals`: the backup
  $(\mathcal T f)(x, a) = \mathbb E[r] + \mathbb E[\sup_{a'} f(x', a')]$, with the last term
  dropped when the next context is of the last level, and the class of the residuals
  $f - \mathcal T f$ of a class of value functions.
* `bellmanEluderDimension`: the greatest distributional eluder dimension of the residuals over
  the steps, for a family of distributions at each step.
* `rollInFamily`, `pointMasses`: the two families of the source at a step, the laws of the
  context and the action under the policies of the class, and the point masses on the pairs whose
  context is of that step.

**Reading.** A long admissible sequence means that the Bellman residuals of the class can keep
surprising the learner: each new distribution reveals an error that the earlier ones hid.

## Conventions

Steps are numbered from $0$: step $h$ here is level $h+1$ in the numbering $1, \dots, H$ of the
source. The family of a step holds measures on the pairs of a context and an action, and the point
masses of a step are those on a context of that step: the level is a component of the context and
one residual class serves every step, so a family of all the point masses would let one admissible
sequence mix the steps and add their dimensions instead of taking the greatest. With horizon $2$,
contexts $p$ of level $0$ and $q$ of level $1$ followed by one of level $2$, one action, mean
rewards $0$, two value functions whose residuals are $(1, 0)$ and $(0, 1)$ at $(p, q)$, and
$\varepsilon = 1/2$, each step has distributional eluder dimension $1$, while all the point masses
together give $2$.

The expectations are Bochner integrals, which are $0$ for a function that is not integrable, and
the definitions take any real tolerance. The policies $\pi_f$ of the value
functions are an argument, as in the Bellman rank: no definition needs them greedy.

## References

* C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL Problems,
  and Sample-Efficient Algorithms*, NeurIPS 2021, arXiv:2102.00815, Definitions 6, 7 and 8.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open MeasureTheory

universe u v

/-- **Independence of a distribution from earlier ones.** Let $\mathcal G$ be a class of real
functions on a measurable space $\mathcal Z$, let $\varepsilon$ be a real number, let
$\mu_1, \dots, \mu_n$ be measures on $\mathcal Z$ and let $\nu$ be one more. The distribution
$\nu$ is $\varepsilon$-independent of $\mu_1, \dots, \mu_n$ with respect to $\mathcal G$ when one
$g \in \mathcal G$ satisfies

$$
\sqrt{\sum_{i=1}^n \big(\mathbb E_{\mu_i}[g]\big)^2} \le \varepsilon \quad \text{and} \quad
\big|\mathbb E_\nu[g]\big| > \varepsilon ,
$$

that is, when some function of the class is small on average under all the earlier distributions
and large under $\nu$.

Source: C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL
Problems, and Sample-Efficient Algorithms*, NeurIPS 2021, arXiv:2102.00815, in
substance. -/
def DistIndependent {Z : Type u} [MeasurableSpace Z] (𝒢 : Set (Z → ℝ)) (ε : ℝ)
    (μs : List (Measure Z)) (ν : Measure Z) : Prop :=
  ∃ g ∈ 𝒢, Real.sqrt ((μs.map fun μ ↦ (∫ z, g z ∂μ) ^ 2).sum) ≤ ε ∧ ε < |∫ z, g z ∂ν|

/-- **Admissible sequences of distributions.** Let $\mathcal G$ be a class of real functions on a
measurable space $\mathcal Z$, let $\Pi$ be a family of measures on $\mathcal Z$ and let
$\varepsilon$ be a real number. A list $\rho_1, \dots, \rho_n$ is admissible at $\varepsilon$ when
every $\rho_i$ lies in $\Pi$ and, for one shared tolerance $\varepsilon' \ge \varepsilon$, every
$\rho_i$ is $\varepsilon'$-independent of $\rho_1, \dots, \rho_{i-1}$ with respect to
$\mathcal G$.

Source: C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL
Problems, and Sample-Efficient Algorithms*, NeurIPS 2021, arXiv:2102.00815, in
substance. -/
def DistAdmissible {Z : Type u} [MeasurableSpace Z] (𝒢 : Set (Z → ℝ)) (𝒟 : Set (Measure Z))
    (ε : ℝ) (ρs : List (Measure Z)) : Prop :=
  (∀ ρ ∈ ρs, ρ ∈ 𝒟) ∧ ∃ ε' : ℝ, ε ≤ ε' ∧
    ∀ i : Fin ρs.length, DistIndependent 𝒢 ε' (ρs.take i.val) (ρs.get i)

/-- **Distributional eluder dimension.** Let $\mathcal G$ be a class of real functions on a
measurable space $\mathcal Z$, let $\Pi$ be a family of measures on $\mathcal Z$ and let
$\varepsilon$ be a real number. The distributional eluder dimension
$\dim_{\mathrm{DE}}(\mathcal G, \Pi, \varepsilon)$ is the supremum, in the extended naturals, of
the lengths of the lists of measures of $\Pi$ that are admissible at $\varepsilon$. It is
$\infty$ when these lengths are unbounded.

Source: C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL
Problems, and Sample-Efficient Algorithms*, NeurIPS 2021, arXiv:2102.00815, in
substance. -/
noncomputable def distEluderDimension {Z : Type u} [MeasurableSpace Z] (𝒢 : Set (Z → ℝ))
    (𝒟 : Set (Measure Z)) (ε : ℝ) : ℕ∞ :=
  sSup {n | ∃ ρs : List (Measure Z), DistAdmissible 𝒢 𝒟 ε ρs ∧ n = (ρs.length : ℕ∞)}

/-- **The distributional eluder dimension decreases with the tolerance.** For a class
$\mathcal G$, a family $\Pi$ and reals $\varepsilon \le \varepsilon'$,

$$
\dim_{\mathrm{DE}}(\mathcal G, \Pi, \varepsilon') \le
  \dim_{\mathrm{DE}}(\mathcal G, \Pi, \varepsilon) ,
$$

since a sequence admissible at the larger tolerance is admissible at the smaller one.

Source: derived here. -/
theorem distEluderDimension_antitone {Z : Type u} [MeasurableSpace Z] (𝒢 : Set (Z → ℝ))
    (𝒟 : Set (Measure Z)) {ε ε' : ℝ} (h : ε ≤ ε') :
    distEluderDimension 𝒢 𝒟 ε' ≤ distEluderDimension 𝒢 𝒟 ε := by
  refine sSup_le_sSup fun n ⟨ρs, ⟨hmem, ε'', hε'', hind⟩, hn⟩ ↦ ⟨ρs, ⟨hmem, ε'', h.trans hε'',
    hind⟩, hn⟩

/-- **The distributional eluder dimension grows with the class and with the family.** For classes
$\mathcal G \subseteq \mathcal G'$, families $\Pi \subseteq \Pi'$ and a real $\varepsilon$,

$$
\dim_{\mathrm{DE}}(\mathcal G, \Pi, \varepsilon) \le
  \dim_{\mathrm{DE}}(\mathcal G', \Pi', \varepsilon) .
$$

Source: derived here. -/
theorem distEluderDimension_mono {Z : Type u} [MeasurableSpace Z] {𝒢 𝒢' : Set (Z → ℝ)}
    {𝒟 𝒟' : Set (Measure Z)} (hG : 𝒢 ⊆ 𝒢') (h𝒟 : 𝒟 ⊆ 𝒟') (ε : ℝ) :
    distEluderDimension 𝒢 𝒟 ε ≤ distEluderDimension 𝒢' 𝒟' ε := by
  refine sSup_le_sSup fun n ⟨ρs, ⟨hmem, ε'', hε'', hind⟩, hn⟩ ↦
    ⟨ρs, ⟨fun ρ hρ ↦ h𝒟 (hmem ρ hρ), ε'', hε'', fun i ↦ ?_⟩, hn⟩
  obtain ⟨g, hg, h1, h2⟩ := hind i
  exact ⟨g, hG hg, h1, h2⟩

/-- **An empty class has distributional eluder dimension zero.** For the empty class of
functions, every family $\Pi$ and every real $\varepsilon$, the only admissible list is the empty
one, so $\dim_{\mathrm{DE}}(\emptyset, \Pi, \varepsilon) = 0$.

Source: derived here. -/
theorem distEluderDimension_empty {Z : Type u} [MeasurableSpace Z] (𝒟 : Set (Measure Z))
    (ε : ℝ) : distEluderDimension (∅ : Set (Z → ℝ)) 𝒟 ε = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro n ⟨ρs, ⟨-, ε', -, hind⟩, rfl⟩
  rcases ρs with _ | ⟨ρ, ρs⟩
  · simp
  · obtain ⟨g, hg, -⟩ := hind ⟨0, by simp⟩
    exact absurd hg (Set.notMem_empty g)

namespace ContextualDecisionProcess

variable {X A : Type u} {H : ℕ} {level : X → Fin (H + 1)} [MeasurableSpace X]
  [MeasurableSingletonClass X]

/-- **Bellman backup of a value function.** Let $M$ be a model of a contextual decision process
with horizon $H$ on contexts $\mathcal X$, whose singletons are measurable, and actions
$\mathcal A$, and let $f : \mathcal X \times \mathcal A \to \mathbb R$ be a value function. Its
Bellman backup is

$$
(\mathcal T f)(x, a) = \mathbb E_{r \sim R(x,a)}[r] +
  \mathbb E_{x' \sim P_{x,a}}\Big[\sup_{a'} f(x', a')\Big],
$$

the second term dropped at the contexts $x'$ of the last level, the convention that a value
function vanishes after the last step. The supremum is the supremum in the real numbers, a
maximum for finitely many actions, and $0$ when there is no action or when the values
$f(x', a')$ are not bounded above. The expectation is a Bochner integral, $0$ for a function
that is not integrable.

Source: derived here, the operator $\mathcal T_h$ of C. Jin, Q. Liu and S. Miryoosefi, *Bellman
Eluder Dimension: New Rich Classes of RL Problems, and Sample-Efficient Algorithms*, NeurIPS
2021, arXiv:2102.00815, Section 3, with the level of a context in place of its index. -/
noncomputable def bellmanBackup (M : ContextualDecisionProcess X A level) (f : X → A → ℝ)
    (x : X) (a : A) : ℝ :=
  M.meanReward x a +
    ∫ x', (if (level x' : ℕ) < H then ⨆ a', f x' a' else 0) ∂(M.trans x a).toMeasure

/-- **Bellman residuals of a class of value functions.** Let $M$ be a model of a contextual
decision process on contexts $\mathcal X$, whose singletons are measurable, and actions
$\mathcal A$, and let $\mathcal F$ be a class of value functions. Its class of Bellman residuals
is

$$
(I - \mathcal T)\mathcal F = \{(x, a) \mapsto f(x, a) - (\mathcal T f)(x, a) : f \in \mathcal F\},
$$

the functions on the pairs of a context and an action measuring how far a value function is from
its own backup.

Source: C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL
Problems, and Sample-Efficient Algorithms*, NeurIPS 2021, arXiv:2102.00815, Section 3, in
substance. -/
def bellmanResiduals (M : ContextualDecisionProcess X A level) (𝓕 : Set (X → A → ℝ)) :
    Set (X × A → ℝ) :=
  {g | ∃ f ∈ 𝓕, g = fun z ↦ f z.1 z.2 - M.bellmanBackup f z.1 z.2}

variable [MeasurableSpace A]

/-- **The family of the point masses of a step.** For a process whose contexts carry their level
and a step $h$, the set of the point masses on the pairs of a context of level $h$ and an action,
the second family of the source, which measures each such pair on its own.

Source: C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL
Problems, and Sample-Efficient Algorithms*, NeurIPS 2021, arXiv:2102.00815, in substance. -/
def pointMasses (level : X → Fin (H + 1)) (h : ℕ) : Set (Measure (X × A)) :=
  {μ | ∃ z : X × A, (level z.1 : ℕ) = h ∧ μ = Measure.dirac z}

/-- **Bellman eluder dimension.** Let $M$ be a model of a contextual decision process with
horizon $H$ on contexts $\mathcal X$, whose singletons are measurable, and actions $\mathcal A$,
let $\mathcal F$ be a class of value functions, let $\Pi_h$ be a family of measures on the pairs
of a context and an action for each step $h$, and let $\varepsilon$ be a real number. The Bellman
eluder dimension is

$$
\dim_{\mathrm{BE}}(\mathcal F, \Pi, \varepsilon) =
  \max_{h < H} \dim_{\mathrm{DE}}\big((I - \mathcal T)\mathcal F, \Pi_h, \varepsilon\big),
$$

the greatest distributional eluder dimension of the Bellman residuals over the steps, and $0$ for
a horizon $H = 0$.

Source: C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL
Problems, and Sample-Efficient Algorithms*, NeurIPS 2021, arXiv:2102.00815, in
substance. -/
noncomputable def bellmanEluderDimension (M : ContextualDecisionProcess X A level)
    (𝓕 : Set (X → A → ℝ)) (𝒟 : ℕ → Set (Measure (X × A))) (ε : ℝ) : ℕ∞ :=
  ⨆ h : Fin H, distEluderDimension (M.bellmanResiduals 𝓕) (𝒟 h) ε

/-- **The roll-in family of a step.** Let $M$ be a model of a contextual decision process on
contexts $\mathcal X$, whose singletons are measurable, and actions $\mathcal A$, let
$\mathcal F$ be a class of value functions, each with a policy $\pi_f$, and let $h$ be a step.
The roll-in family at $h$ is the set of the laws of the pair $(x_h, \pi_f(x_h))$ of the context
reached after $h$ steps of $\pi_f$ and the action it takes there, one law for each $f$ of the
class. With $\pi_f$ greedy for $f$, that is $f(x, a) \le f(x, \pi_f(x))$ for every context $x$
and action $a$, it is the roll-in family of the source.

Source: C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL
Problems, and Sample-Efficient Algorithms*, NeurIPS 2021, arXiv:2102.00815, in substance, for
the greedy policies of the class. -/
def rollInFamily (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A)
    (𝓕 : Set (X → A → ℝ)) (h : ℕ) : Set (Measure (X × A)) :=
  {μ | ∃ f ∈ 𝓕, μ = ((M.contextLaw (pol f) h).map fun x ↦ (x, pol f x)).toMeasure}

omit [MeasurableSingletonClass X] in
/-- **A process of horizon zero has Bellman eluder dimension zero.** For a model of a contextual
decision process with horizon $H = 0$, every class of value functions, every family of measures
and every real tolerance, the Bellman eluder dimension is $0$, since there is no step.

Source: derived here. -/
theorem bellmanEluderDimension_of_horizon_eq_zero {level : X → Fin (0 + 1)}
    (M : ContextualDecisionProcess X A level) (𝓕 : Set (X → A → ℝ))
    (𝒟 : ℕ → Set (Measure (X × A))) (ε : ℝ) : M.bellmanEluderDimension 𝓕 𝒟 ε = 0 := by
  rw [bellmanEluderDimension]
  exact iSup_of_empty _

omit [MeasurableSingletonClass X] in
/-- **An empty class has Bellman eluder dimension zero.** For a model of a contextual decision
process, the empty class of value functions, every family of measures and every real tolerance,
the Bellman eluder dimension is $0$.

Source: derived here. -/
theorem bellmanEluderDimension_empty (M : ContextualDecisionProcess X A level)
    (𝒟 : ℕ → Set (Measure (X × A))) (ε : ℝ) : M.bellmanEluderDimension ∅ 𝒟 ε = 0 := by
  have hres : M.bellmanResiduals ∅ = (∅ : Set (X × A → ℝ)) := by
    ext g
    simp [bellmanResiduals]
  rw [bellmanEluderDimension, hres]
  exact iSup_eq_bot.2 fun h ↦ distEluderDimension_empty _ _

end ContextualDecisionProcess

end Cslib.Algorithms.Lean.MarkovDecision

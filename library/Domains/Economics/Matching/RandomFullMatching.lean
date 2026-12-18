/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Independence.FubiniExtension
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Random full matching independent in types

In Duffie and Sun's model of random matching, a continuum of agents, each of one of finitely many
types, is matched in pairs at random. A random full matching assigns to each sample point a
matching of all the agents in pairs such that, for almost every agent, the type of the partner has
the type distribution of the population; it is independent in types when the partners' types of
almost every two agents are independent.
`Domains.Economics.Matching.RandomFullMatching.IsIndependentRandomFullMatching` states this for any
measures, σ-algebra and type map, and `randomFullMatchingIndependentInTypes` gives it with its
specification on the source's spaces.

## Main definitions

* `IsFullMatching` and `IsRandomFullMatching`: a full matching, and a random full matching with its
  type process.
* `Domains.Economics.Matching.RandomFullMatching.IsIndependentRandomFullMatching`: random full
  matching independent in types, for any measures, σ-algebra on `I × Ω` and type map.
* `randomFullMatchingIndependentInTypes`: the same predicate with its specification, on an atomless
  probability space of agents with a Fubini extension.

## References

* [D. Duffie and Y. Sun, *Existence of independent random matching* (§2.1, Definitions 2.1 and
  2.2; §2.2, Definition 2.3)][duffie2007existence]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Economics.RandomFullMatchingIndependentInTypesWanted

-- A full matching of the agents. It has no docstring, and so no page of its own: the docstrings of
-- `Domains.Economics.Matching.RandomFullMatching.IsIndependentRandomFullMatching` and
-- `randomFullMatchingIndependentInTypes` state it.
@[nolint docBlame]
def IsFullMatching (I : Type*) (φ : I → I) : Prop :=
  Function.Bijective φ ∧ ∀ i, φ i ≠ i ∧ φ (φ i) = i

-- A random full matching, for the same reason without a docstring.
@[nolint docBlame]
def IsRandomFullMatching (I Ω : Type*) [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) (P : Measure Ω) (mW : MeasurableSpace (I × Ω))
    (K : ℕ) (α : I → Fin K) (π : I × Ω → I) : Prop :=
  (∀ ω, IsFullMatching I (fun i => π (i, ω))) ∧
    Measurable[mW] (fun z : I × Ω => α (π z)) ∧
    ∀ᵐ i ∂μ, HasLaw (fun ω : Ω => α (π (i, ω))) (μ.map α) P

end WantedExt.Economics.RandomFullMatchingIndependentInTypesWanted

namespace Domains.Economics.Matching.RandomFullMatching

open WantedExt.Economics.RandomFullMatchingIndependentInTypesWanted

/-- **Random full matching independent in types, for any measures.** Let $I$ be a set of agents and
$\Omega$ a set of sample points, each with a σ-algebra, let $\lambda$ be a measure on $I$ and $P$ a
measure on $\Omega$, let $\mathcal W$ be a σ-algebra on $I \times \Omega$, let $K$ be a natural
number, and let $\alpha$ map each agent to a type in $\{1, \dots, K\}$, with $p$ the image of
$\lambda$ under $\alpha$, read as the Dirac measure at one fixed type when $\alpha$ is not
$\lambda$-almost everywhere measurable. A full matching is a bijection $\varphi$ of $I$ with
$\varphi(i) \ne i$ and $\varphi(\varphi(i)) = i$ for every agent $i$. A map $\pi$ from
$I \times \Omega$ to $I$ is a random full matching independent in types when the following hold,
where $g(i, \omega) = \alpha(\pi(i, \omega))$ is the type of the partner of agent $i$ at $\omega$:

- for every $\omega \in \Omega$, the map $i \mapsto \pi(i, \omega)$ is a full matching;
- $g$ is measurable for $\mathcal W$;
- for $\lambda$-almost every agent $i$, the map $g(i, \cdot)$ is $P$-almost everywhere measurable
  and the image of $P$ under it is $p$;
- for $\lambda$-almost every agent $i$, for $\lambda$-almost every agent $j$, the maps
  $g(i, \cdot)$ and $g(j, \cdot)$ are independent with respect to $P$: for all sets $A$ and $B$ of
  types, $P(\{g(i, \cdot) \in A\} \cap \{g(j, \cdot) \in B\}) = P(\{g(i, \cdot) \in A\})\,
  P(\{g(j, \cdot) \in B\})$.

The measures need not be probability measures, and $\mathcal W$ need not be related to the
σ-algebras of $I$ and $\Omega$.

Source: [D. Duffie and Y. Sun, *Existence of independent random matching* (§2.1, Definition 2.2;
§2.2, Definition 2.3)][duffie2007existence], stated there for an atomless probability space of
agents, a probability space of sample points, a Fubini extension of their product and a measurable
type function with $K \ge 1$ types; here the measures, the σ-algebra on $I \times \Omega$, $K$ and
the type map are arbitrary. -/
def IsIndependentRandomFullMatching (I Ω : Type*) [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) (P : Measure Ω) (mW : MeasurableSpace (I × Ω)) (K : ℕ) (α : I → Fin K)
    (π : I × Ω → I) : Prop :=
  IsRandomFullMatching I Ω μ P mW K α π ∧ IsEssPairwiseIndep P μ (fun i ω => α (π (i, ω)))

end Domains.Economics.Matching.RandomFullMatching

namespace WantedExt.Economics.RandomFullMatchingIndependentInTypesWanted

-- The probability instances, `hμ`, `Q`, `hQ`, `hK` and `hα` belong to the statement;
-- `IsIndependentRandomFullMatching` needs none of them.
set_option linter.unusedVariables false in
/-- **Random full matching independent in types.** Let `(I × Ω, mW, Q)` be a Fubini
extension of the agent probability space `(I, μ)` and sample probability space `(Ω, P)`.
The hypothesis `hμ` expresses atomlessness: every measurable set of positive measure
contains a measurable subset of strictly smaller positive measure. Let `α : I → Fin K`
be measurable, with `1 ≤ K` making the finite type set nonempty. Here `Fin K` labels
the source's types `{1, …, K}`; put `I_k = {i | α i = k}`, `p_k = μ I_k` and
`p = μ.map α`.

A full matching is a bijection with no fixed points that is an involution. A random
full matching `π : I × Ω → I` has a full matching section for every `ω`, its type
process `g = α ∘ π` is measurable for the extension σ-algebra `mW`, and for `μ`-almost
every `i`, `g_i` has law `p`. Thus, for each type `k`, the probability that agent `i`
is matched to type `k` is `p_k`, by `HasLaw.measure_eq`. It is independent in types
when `g` is essentially pairwise independent under `P`, indexed by `μ`.

The wanted data is the predicate on supplied maps `π`, specified by equality to the
conjunction of random full matching and essential pairwise independence. It does
not select a matching or assert that any matching exists.

Source: D. Duffie and Y. Sun, "Existence of independent random matching",
The Annals of Applied Probability 17(1):386–419, 2007,
https://doi.org/10.1214/105051606000000673, Section 2.1 (Definitions 2.1 and 2.2,
footnote 8) and Section 2.2 (Definition 2.3). Theorem 2.4, concerning existence on
a specially constructed hyperfinite agent space with Loeb measures, is not stated here. -/
@[nolint unusedArguments]
def randomFullMatchingIndependentInTypes
    (I Ω : Type*) [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) [IsProbabilityMeasure μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (mW : MeasurableSpace (I × Ω)) (Q : Measure[mW] (I × Ω))
    (hQ : IsFubiniExtension μ P mW Q)
    (K : ℕ) (hK : 1 ≤ K) (α : I → Fin K) (hα : Measurable α) :
    { r : (I × Ω → I) → Prop //
      r = fun π => IsRandomFullMatching I Ω μ P mW K α π ∧
        IsEssPairwiseIndep P μ (fun i ω => α (π (i, ω))) } :=
  ⟨Domains.Economics.Matching.RandomFullMatching.IsIndependentRandomFullMatching I Ω μ P mW K α,
    rfl⟩

end WantedExt.Economics.RandomFullMatchingIndependentInTypesWanted

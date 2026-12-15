/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.RecursiveIndependenceConsistency
public import MathlibExt.Probability.Statistics.RecursiveIndependenceRelevance

/-!
# Consistency of recursive independence testing for the relevant set

For a PCWT law, the probability that the output of recursive independence testing differs from
the set of relevant predictors tends to zero when every pairwise marginal decision is consistent
(`tendsto_relevance_error`).

The search part is `tendsto_search_error`: when every pairwise decision converges in probability
to a fixed relation, the output converges in probability to the vertices other than the response
that are reachable from it along that relation. Applied to the marginal dependence relation, and
combined with `relevant_iff_marginal_path`, which identifies those vertices with the relevant
predictors for a PCWT law, it gives the theorem.

Source: R. Nilsson, J. M. Peña, J. Björkegren and J. Tegnér, *Detecting multivariate
differentially expressed genes*, BMC Bioinformatics 8 (2007), 150, in its PubMed Central full text
(PMC1885271, the version read): equation (2), which defines the set of multivariate differentially
expressed genes, and the subsection *Consistency of the RIT algorithm* of *Results*, which derives
the consistency of the RIT algorithm from its Theorem 1, assuming that the independence tests used
are consistent.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

open MeasureTheory ProbabilityTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]

-- A Boolean decision differs from the decision of a proposition exactly when it does not agree
-- with the proposition.
private theorem ne_decide_iff_not_iff (b : Bool) (p : Prop) [Decidable p] :
    b ≠ decide p ↔ ¬ (b = true ↔ p) := by
  cases b <;> by_cases hp : p <;> simp [hp]

/-- With a fixed set of predictors and a PCWT law, the probability that the Recursive
Independence Test (RIT) returns a set different from the relevant set of Eq. (2) tends to zero
when every pairwise marginal decision is consistent under both nulls and alternatives.

Source: [R. Nilsson, J. M. Peña, J. Björkegren and J. Tegnér, *Detecting multivariate
differentially expressed genes*, BMC Bioinformatics 8 (2007), 150 (Eq. (2), Fig. 2A and
the paragraph after Theorem 1)][nilsson2007detecting]. -/
theorem tendsto_relevance_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (ν : ∀ i, Measure (E i))
    [∀ i, SigmaFinite (ν i)] (hp : IsPCWT μ ν) (y : V)
    (P : ℕ → Measure Ω) [∀ m, IsProbabilityMeasure (P m)]
    (test : ℕ → Ω → V → V → Bool) (output : ℕ → Ω → Finset V)
    (run : ∀ m ω, ∃ c, SearchRun (test m ω) {y} (Finset.univ.erase y) (output m ω) c)
    (consistent : ∀ i j, Filter.Tendsto (fun m => P m {ω |
      ¬ (test m ω i j = true ↔ MarginalEdge μ i j)}) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => P m {ω | ∃ k, ¬ (k ∈ output m ω ↔ Relevant μ y k)})
      Filter.atTop (nhds 0) := by
  classical
  refine (tendsto_search_error P y (fun i j => decide (MarginalEdge μ i j)) test output run
    fun i j => (consistent i j).congr fun m => ?_).congr fun m => ?_
  · congr 1
    ext ω
    exact (ne_decide_iff_not_iff _ _).symm
  · congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, relevant_iff_marginal_path μ ν hp]

end MathlibExt.Probability.RecursiveIndependence

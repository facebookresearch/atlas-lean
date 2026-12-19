/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.RecursiveIndependence
public import CSLibExt.MachineLearning.GraphicalModels.DSeparationGraphoid

/-!
# Positive laws faithful to a DAG are PCWT

Let `μ` be a probability law of a finite family of observations, mutually absolutely continuous
with a product of reference measures. Suppose that `μ` is faithful to a DAG `G`: for every
disjoint triple of blocks, block conditional independence (`BlockCI`) holds exactly when
d-separation (`DSeparated`) does. Then `μ` is PCWT: its positivity is the mutual absolute
continuity, and composition and weak transitivity carry over from d-separation
(`DSeparated.union_right`, `DSeparated.weak_transitivity`) through faithfulness. Neither of these
properties of d-separation needs acyclicity, so the proof does not use that `G` is acyclic.

The theorem keeps the name and the docstring of the wanted statement that it proves.

## Main results

* `MathlibExt.Probability.RecursiveIndependence.isPCWT_of_faithful`

Source: R. Nilsson, J. M. Peña, J. Björkegren and J. Tegnér, *Detecting multivariate
differentially expressed genes*, BMC Bioinformatics 8 (2007), 150, section "Biological relevance
of the PCWT class", Theorem 2: any strictly positive distribution faithful to a Bayesian network
is PCWT. J. M. Peña, R. Nilsson, J. Björkegren and J. Tegnér, *Identifying the relevant nodes
without learning the model*, Proc. UAI 2006, pp. 367–374, numbering of
[arXiv:1206.6847v1](https://arxiv.org/abs/1206.6847v1) (the version read), §2, p. 2: probability
distributions faithful to a DAG satisfy composition and weak transitivity.
-/

public section

namespace MathlibExt.Probability.RecursiveIndependence

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.GraphicalModels

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]

-- The hypothesis `hG` (acyclicity of `G`) belongs to the wanted statement and is kept, but the
-- proof does not use it: composition and weak transitivity of d-separation hold in every digraph.
-- The unused-variables linter is off for this reason.
set_option linter.unusedVariables false in
/-- For a positive law, faithfulness to some DAG implies PCWT. Faithfulness is the equivalence
between conditional independence and d-separation for every disjoint triple, not just the
one-way global Markov property.

Source: [R. Nilsson, J. M. Peña, J. Björkegren and J. Tegnér, *Detecting multivariate
differentially expressed genes*, BMC Bioinformatics 8 (2007), 150
(Theorem 2 in Results)][nilsson2007detecting]. -/
theorem isPCWT_of_faithful (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (ν : ∀ i, Measure (E i)) [∀ i, SigmaFinite (ν i)] (h₁ : μ ≪ Measure.pi ν)
    (h₂ : Measure.pi ν ≪ μ) (G : Digraph V) (hG : G.IsAcyclic)
    (hf : ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      (BlockCI μ A B S ↔ DSeparated G (A : Set V) (B : Set V) S)) : IsPCWT μ ν := by
  refine ⟨h₁, h₂, ⟨?_, ?_⟩⟩
  · intro A B C S hAB hAC hAS hBC hBS hCS hB hC
    have hd := ((hf A B S hAB hAS hBS).1 hB).union_right ((hf A C S hAC hAS hCS).1 hC)
    refine (hf A (B ∪ C) S (Finset.disjoint_union_right.2 ⟨hAB, hAC⟩) hAS
      (Finset.disjoint_union_left.2 ⟨hBS, hCS⟩)).2 ?_
    rwa [Finset.coe_union]
  · intro A B S k hAB hAS hBS hkA hkB hkS h hk
    have hAk : Disjoint A {k} := Finset.disjoint_singleton_right.2 hkA
    have hkB' : Disjoint {k} B := Finset.disjoint_singleton_left.2 hkB
    have hkS' : Disjoint {k} S := Finset.disjoint_singleton_left.2 hkS
    have hd := (hf A B S hAB hAS hBS).1 h
    have hdk := (hf A B (insert k S) hAB (Finset.disjoint_insert_right.2 ⟨hkA, hAS⟩)
      (Finset.disjoint_insert_right.2 ⟨hkB, hBS⟩)).1 hk
    rcases hd.weak_transitivity hdk with hl | hr
    · exact Or.inl ((hf A {k} S hAk hAS hkS').2 (by rwa [Finset.coe_singleton]))
    · exact Or.inr ((hf {k} B S hkB' hkS' hBS).2 (by rwa [Finset.coe_singleton]))

end MathlibExt.Probability.RecursiveIndependence

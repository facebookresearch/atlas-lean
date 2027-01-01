/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.RDFGraphs

/-!
# RDF graphs with three copies of the natural numbers

The three terms labeled zero belong to different parts of the vocabulary.
-/

namespace Cslib.Databases.RDF.Test

private abbrev U := Term ℕ ℕ ℕ

example : (Term.iri 0 : U).IsConstant ∧ ¬ (Term.blank 0 : U).IsConstant ∧
    (Term.literal 0 : U).IsConstant := by
  simp [Term.isConstant_iff]

-- Both kinds of subject and all three kinds of object occur.
private def sample : Graph ℕ ℕ ℕ :=
  {(.inr 0, 0, .literal 0), (.inl 0, 0, .blank 0), (.inr 0, 0, .iri 0)}

example : (sample.map Triple.toTerms).card = 3 := by
  rw [Finset.card_map]
  decide

example : (.blank 0, .iri 0, .literal 0) ∈ sample.map Triple.toTerms := by
  decide

example : ((.literal 0, .iri 0, .blank 0) : U × U × U) ∉ Set.range Triple.toTerms := by
  apply mt (Triple.mem_range_toTerms_iff _ _ _).mp
  simp

example : ((.iri 0, .blank 0, .iri 0) : U × U × U) ∉ Set.range Triple.toTerms := by
  apply mt (Triple.mem_range_toTerms_iff _ _ _).mp
  simp

example : ((.iri 0, .literal 0, .blank 0) : U × U × U) ∉ Set.range Triple.toTerms := by
  apply mt (Triple.mem_range_toTerms_iff _ _ _).mp
  simp

example : ∃! G : Graph ℕ ℕ ℕ, ↑(G.map Triple.toTerms) = (∅ : Set (U × U × U)) := by
  rw [existsUnique_graph_iff]
  simp

example : ∃! G : Graph ℕ ℕ ℕ,
    ↑(G.map Triple.toTerms) = ({(.blank 0, .iri 0, .blank 0)} : Set (U × U × U)) := by
  rw [existsUnique_graph_iff]
  simp

-- The coded facts include the first triple but exclude the same query with a blank predicate.
example : ∃ (code : U → ℕ) (facts : Finset Datalog.Fact), facts.card = 3 ∧
    (code (.iri 0), [code (.blank 0), code (.literal 0)]) ∈ facts ∧
    (code (.blank 0), [code (.blank 0), code (.literal 0)]) ∉ facts := by
  obtain ⟨code, card, mem⟩ := sample.exists_datalog_facts
  refine ⟨code, _, card.trans (by decide), (mem _ _ _).mpr ?_, mt (mem _ _ _).mp ?_⟩
  · decide
  · decide

end Cslib.Databases.RDF.Test

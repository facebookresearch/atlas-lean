/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.TermListCollection

/-!
# Positional indexes

For each term, a positional index records the matching documents and all token positions
within them. Both document numbers and positions start at one.
-/

@[expose] public section

namespace Cslib.InformationRetrieval.TermListCollection

variable {N : ℕ} {α : Type*} [DecidableEq α] (D : TermListCollection N α) (t : α)

/-- The positional index of a collection of `N` term lists, with decidable equality on terms,
maps each term to its positional postings. These are the pairs of a document number and the
strictly increasing list of all positions of that term in the document. Only documents with
at least one occurrence appear, in strictly increasing order. Document `d : Fin N` has number
`d.val + 1`, and position one is the first token. The document list is the list of first
components. The list has one entry per matching document; the number of occurrences of the term
is the sum of the lengths of the position lists (see `sum_lengths_positionalIndex`). An absent
term has empty postings, including when `N = 0`.

Source: [C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*
(§2.4.2)][manning2008introir] (not read; unverified). -/
def positionalIndex : List (ℕ × List ℕ) :=
  (postings D.toCorpus t).map fun d => (d.val + 1, (D d).findIdxs (· == t) 1)

/-- **Sum lengths positional index.**
For any term in a term type with decidable equality and any finite collection of term
lists, the sum of the lengths of its position lists in the positional index equals its count
in the concatenation of all documents.

Source: The identity is proved in this module. The positional index notion is from
[C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*
(§2.4.2)][manning2008introir] (not read; unverified). -/
theorem sum_lengths_positionalIndex :
    ((D.positionalIndex t).map fun entry => entry.2.length).sum =
      ((List.finRange N).flatMap D).count t := by
  simp only [positionalIndex, postings, List.map_map, List.count_flatMap, Function.comp_def,
    List.length_findIdxs, ← List.count_eq_countP, toCorpus, Multiset.mem_coe]
  induction List.finRange N with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : t ∈ D d
    · simp [h, ih]
    · simp [h, ih, List.count_eq_zero.mpr h]

end Cslib.InformationRetrieval.TermListCollection

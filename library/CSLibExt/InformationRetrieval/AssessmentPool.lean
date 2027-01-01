/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.TestCollection
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.PNat.Basic

/-!
# Pooling relevance judgments

`assessmentPool` selects documents to judge, independently of any scoring rule. Under
`TestCollection.relevant_iff`, only `some true` counts as relevant. An unjudged document
and one judged nonrelevant have different `qrels` entries, `none` and `some false`.
-/

@[expose] public section

namespace Cslib.InformationRetrieval

variable {N : ℕ} {Q S : Type*} [Fintype S]

/-- **Pooling relevance judgments for a test collection.** For topic `q`, pool the first
`b` entries of each system's ranked list in a finite document collection. The depth is
positive. A shorter list contributes all its entries. Repeated documents occupy positions
in a list but occur only once in the pool, even across systems. The usual family is
nonempty; the same definition gives the empty pool for an empty family.

Source: [C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*
(online edition, 2009, §8.1, p. 152, and §8.5)][manning2008ir] (not read; unverified).

Source: S. Robertson, *On the history of evaluation in IR*, Journal of Information Science
34(4) (2008), author preprint, §4 (not read; unverified). -/
def assessmentPool (L : S → Q → List (Fin N)) (q : Q) (b : ℕ+) : Finset (Fin N) :=
  Finset.univ.biUnion fun s => ((L s q).take b.val).toFinset

/-- A document is pooled exactly when some system returns it among its first `b` entries
for the topic. -/
theorem mem_assessmentPool (L : S → Q → List (Fin N)) (q : Q) (b : ℕ+) (d : Fin N) :
    d ∈ assessmentPool L q b ↔ ∃ s, d ∈ (L s q).take b.val := by
  simp [assessmentPool]

/-- If a system returns at most `b` documents for a topic, every document it returns
belongs to that topic's pool. -/
theorem subset_assessmentPool_of_length_le (L : S → Q → List (Fin N)) (q : Q) (b : ℕ+) (s : S)
    (h : (L s q).length ≤ b.val) : (L s q).toFinset ⊆ assessmentPool L q b := by
  intro d hd
  exact (mem_assessmentPool L q b d).mpr ⟨s, by simpa [List.take_of_length_le h] using hd⟩

end Cslib.InformationRetrieval

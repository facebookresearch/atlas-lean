/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset

/-!
# A vortex for a near-complete residual hypergraph

An absolute bound on missing common neighbors restricts to any vertex set. In particular a
nested vortex for a near-complete host can be chosen using cardinalities alone, including
for links based at vertices outside the next level.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem restrict_loss {n b : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (h : n - b ≤ (Finset.univ.filter P).card) (U : Finset (Fin n)) :
    U.card - b ≤ (U.filter P).card := by
  classical
  let A := Finset.univ.filter P
  have hA : (Finset.univ \ A).card ≤ b := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    dsimp [A]
    omega
  have hsub : U \ U.filter P ⊆ Finset.univ \ A := by
    intro x hx
    obtain ⟨hxU, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxA ↦
      hn (Finset.mem_filter.mpr ⟨hxU, (Finset.mem_filter.mp hxA).2⟩)⟩
  have h' := (Finset.card_le_card hsub).trans hA
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at h'
  omega

/-- **Restricting a common-neighbor bound.** Suppose $G$ is a family of edges on $n$
vertices, $T$ is a family of sets of vertices, and at least $n-b$ vertices extend every
member of $T$ by a new vertex to a member of $G$. Then each subset $U$ contains at least
$|U|-b$ such common extending vertices. Lower bounds are truncated at $0$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: common neighborhoods in a
near-complete hypergraph)][glockJoosKuhnOsthus2020]. -/
public theorem common_neighbors_in_subset {n b : ℕ} (G T : Finset (Finset (Fin n)))
    (U : Finset (Fin n)) (h : n - b ≤
      (Finset.univ.filter fun x ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∈ G).card) :
    U.card - b ≤ (U.filter fun x ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∈ G).card :=
  restrict_loss _ h U

end MathlibExt.Combinatorics.UniversalCycles

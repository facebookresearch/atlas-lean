/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LinkBatch

/-!
# Protecting a deeper vertex set by the choice of opposite centers
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Insertion capacity for disjoint fans.** Let row $i$ have faces $O_i$ and center $y_i\in Y$.
Suppose the families of sets formed by inserting $y_i$ in the faces of $O_i$ are pairwise
disjoint subfamilies of $G$. For any $s$, the number of rows with $s\in O_i$ is at most the
number of $z\in Y$ such that $s\cup\{z\}\in G$. It is also at most the number of edges in the
union of the fans containing $s$. An insertion may leave $s$ unchanged: the center need not be
outside it.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles;
opposite-face capacity)][glockJoosKuhnOsthus2020]. -/
public theorem opposite_face_capacity {I V : Type*} [Fintype I] [DecidableEq V]
    (O : I → Finset (Finset V)) (y : I → V) (Y : Finset V) (hy : ∀ i, y i ∈ Y)
    (G : Finset (Finset V)) : let fan := fun i ↦ (O i).image (insert (y i))
    (∀ i, fan i ⊆ G) → (∀ i j, i ≠ j → Disjoint (fan i) (fan j)) → ∀ s : Finset V,
      (Finset.univ.filter fun i ↦ s ∈ O i).card ≤ (Y.filter fun z ↦ insert z s ∈ G).card ∧
        (Finset.univ.filter fun i ↦ s ∈ O i).card ≤
          ((Finset.univ.biUnion fan).filter (s ⊆ ·)).card := by
  classical
  intro fan host dis s
  let starts := Finset.univ.filter fun i ↦ s ∈ O i
  have forced (i : I) (hi : i ∈ starts) : insert (y i) s ∈ fan i := by
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).2
  have inj {i j : I} (hi : i ∈ starts) (hj : j ∈ starts) (eq : insert (y i) s = insert (y j) s) :
      i = j := by
    by_contra h
    exact Finset.disjoint_left.mp (dis i j h) (forced i hi) (eq.symm ▸ forced j hj)
  constructor
  · exact Finset.card_le_card_of_injOn y
      (fun i hi ↦ Finset.mem_filter.mpr ⟨hy i, host i (forced i hi)⟩)
      (fun _ hi _ hj he ↦ inj hi hj (congrArg (fun z ↦ insert z s) he))
  · exact Finset.card_le_card_of_injOn (fun i ↦ insert (y i) s) (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, forced i hi⟩, Finset.subset_insert _ _⟩)
      (fun _ hi _ hj he ↦ inj hi hj he)

end MathlibExt.Combinatorics.UniversalCycles

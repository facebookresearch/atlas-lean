/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.FitchReconstructionAccuracy

/-! # Tests for the reconstruction accuracy of Fitch's algorithm

* A cherry with change probability $1/10$ on both edges and the tree $((0, 1), 2)$ carry the
  symmetric four-state model, and every taxon labels exactly one leaf of each.
* In that cherry, given any root state, each taxon is in every other state with probability
  $1/10$; for the root state $0$, the reconstruction accuracy of Fitch's algorithm on the taxon
  $0$, and on both taxa (all taxa), is $7/10$.
* In the cherry with two states and change probability $1/4$ on both edges, the reconstruction
  accuracy of Fitch's algorithm on both taxa, for the root state $0$, is $3/4$.
* For every tree carrying the symmetric model with $r$ states, with every taxon labelling exactly
  one leaf, every taxon $x$ and states $\beta_0 \ne \alpha$, the reconstruction accuracy of
  Fitch's algorithm on $x$ is $1 - (r - 1)$ times the probability that $x$ is in state
  $\beta_0$, given the root state $\alpha$.
* In the tree $((0, 1), 2)$, the reconstruction accuracy of Fitch's algorithm on the taxa $0$
  and $1$, for the root state $0$, is the mean of the probabilities that each of them is in
  state $0$.
* Boundary cases, for the root state $0$: on the four-state cherry, Fitch's algorithm on a tree
  whose two leaves are both labelled by the taxon $0$ has accuracy $7/10$; on a tree with a
  single leaf, Fitch's algorithm on its taxon has accuracy $1$; with a single state, on a cherry
  with weight $1$ on both edges, Fitch's algorithm on both taxa has accuracy $1$.
-/

public section

namespace DomainsTest.Biology.Phylogenetics.FitchReconstructionAccuracy

open Domains.Biology.Phylogenetics.FitchReconstructionAccuracy
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open ProbabilityTheory (stickyKernel stickyKernel_apply sum_stickyKernel)
open Finset

-- The edge of the symmetric four-state model with change probability `p` to each other state: the
-- sticky kernel with uniform redraw probabilities `1 / 4` and persistence `1 - 4 p`.
private noncomputable def edge4 (p : ℝ) : Fin 4 → Fin 4 → ℝ :=
  stickyKernel (fun _ => (Fintype.card (Fin 4) : ℝ)⁻¹) (1 - Fintype.card (Fin 4) * p)

private theorem isSymmetricEdge_edge4 {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 4) :
    IsSymmetricEdge (edge4 p) :=
  ⟨p, h₀, by simpa using h₁, fun _ _ => rfl⟩

-- A cherry with change probability `1 / 10` on both edges.
private noncomputable def cherry : Tree (Fin 2) (Fin 4) ℝ :=
  .node (edge4 (1 / 10)) (.leaf 0) (edge4 (1 / 10)) (.leaf 1)

-- The tree `((0, 1), 2)`: the taxa `0` and `1` share the edge from the root to their parent.
private noncomputable def tree3 : Tree (Fin 3) (Fin 4) ℝ :=
  .node (edge4 (1 / 20)) (.node (edge4 (1 / 20)) (.leaf 0) (edge4 (1 / 20)) (.leaf 1))
    (edge4 (9 / 100)) (.leaf 2)

private theorem isSymmetricModel_cherry : IsSymmetricModel cherry :=
  ⟨isSymmetricEdge_edge4 (by norm_num) (by norm_num),
    isSymmetricEdge_edge4 (by norm_num) (by norm_num), trivial, trivial⟩

private theorem leafLabels_cherry : leafLabels cherry = (univ : Finset (Fin 2)).val := by
  decide

example : IsSymmetricModel tree3 ∧ leafLabels tree3 = (univ : Finset (Fin 3)).val :=
  ⟨⟨isSymmetricEdge_edge4 (by norm_num) (by norm_num),
    isSymmetricEdge_edge4 (by norm_num) (by norm_num),
    ⟨isSymmetricEdge_edge4 (by norm_num) (by norm_num),
      isSymmetricEdge_edge4 (by norm_num) (by norm_num), trivial, trivial⟩, trivial⟩, by decide⟩

-- In a cherry, the left taxon is in state `β` with probability `P α β`.
private theorem leafStateProb_cherry_left {S : Type*} [Fintype S] [DecidableEq S]
    (P Q : S → S → ℝ) (hQ : ∀ a, ∑ c, Q a c = 1) (α β : S) :
    leafStateProb (.node P (.leaf (0 : Fin 2)) Q (.leaf 1) : Tree (Fin 2) S ℝ) 0 α β = P α β := by
  let e : S × S ≃ (Fin 2 → S) := (piFinTwoEquiv fun _ => S).symm
  rw [leafStateProb, Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type]
  simp [e, ← prune_eq_bruteLik, prune, Cslib.Bioinformatics.Phylogenetics.PhyloCSF.leafData]
  rw [← Finset.mul_sum, hQ, mul_one]

-- In a cherry, the right taxon is in state `β` with probability `Q α β`.
private theorem leafStateProb_cherry_right {S : Type*} [Fintype S] [DecidableEq S]
    (P Q : S → S → ℝ) (hP : ∀ a, ∑ b, P a b = 1) (α β : S) :
    leafStateProb (.node P (.leaf (0 : Fin 2)) Q (.leaf 1) : Tree (Fin 2) S ℝ) 1 α β = Q α β := by
  let e : S × S ≃ (Fin 2 → S) := (piFinTwoEquiv fun _ => S).symm
  rw [leafStateProb, Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp [e, ← prune_eq_bruteLik, prune, Cslib.Bioinformatics.Phylogenetics.PhyloCSF.leafData]
  rw [← Finset.sum_mul, hP, one_mul]

-- Each taxon of the cherry is in every state other than the root state with probability `1 / 10`.
example (α β : Fin 4) (h : β ≠ α) :
    leafStateProb cherry 0 α β = 1 / 10 ∧ leafStateProb cherry 1 α β = 1 / 10 := by
  rw [cherry, leafStateProb_cherry_left (edge4 _) (edge4 _) (sum_stickyKernel (by simp) _),
    leafStateProb_cherry_right (edge4 _) (edge4 _) (sum_stickyKernel (by simp) _)]
  norm_num [edge4, stickyKernel_apply, Ne.symm h]

-- For the root state `0`, Fitch's algorithm on the taxon `0` alone has accuracy `7 / 10`.
example : reconstructionAccuracy cherry (.leaf 0 : Tree (Fin 2) (Fin 4) ℝ) 0 = 7 / 10 := by
  rw [reconstructionAccuracy_leaf_eq cherry isSymmetricModel_cherry leafLabels_cherry 0 0
    (1 / 10) fun β hβ => by
      rw [cherry, leafStateProb_cherry_left (edge4 _) (edge4 _) (sum_stickyKernel (by simp) _)]
      norm_num [edge4, stickyKernel_apply, Ne.symm hβ]]
  simp only [Fintype.card_fin]
  norm_num

-- For the root state `0`, Fitch's algorithm on both taxa of the cherry, that is on all taxa, has
-- accuracy `7 / 10`.
example : reconstructionAccuracy cherry cherry 0 = 7 / 10 := by
  have h := reconstructionAccuracy_pair_eq cherry isSymmetricModel_cherry leafLabels_cherry 0 1
    (edge4 (1 / 10)) (edge4 (1 / 10)) 0 (1 / 10)
    (fun β hβ => by
      rw [cherry, leafStateProb_cherry_left (edge4 _) (edge4 _) (sum_stickyKernel (by simp) _)]
      norm_num [edge4, stickyKernel_apply, Ne.symm hβ])
    (fun β hβ => by
      rw [cherry, leafStateProb_cherry_right (edge4 _) (edge4 _) (sum_stickyKernel (by simp) _)]
      norm_num [edge4, stickyKernel_apply, Ne.symm hβ])
  simp only [Fintype.card_fin] at h
  exact h.trans (by norm_num)

-- The edge of the symmetric two-state model with change probability `p`: the sticky kernel with
-- uniform redraw probabilities `1 / 2` and persistence `1 - 2 p`.
private noncomputable def edge2 (p : ℝ) : Fin 2 → Fin 2 → ℝ :=
  stickyKernel (fun _ => (Fintype.card (Fin 2) : ℝ)⁻¹) (1 - Fintype.card (Fin 2) * p)

-- With two states and change probability `1 / 4` on both edges of a cherry, the characters
-- `00`, `01`, `10`, `11` have probabilities `9/16`, `3/16`, `3/16`, `1/16` given the root state
-- `0`, and Fitch's root sets `{0}`, `{0, 1}`, `{0, 1}`, `{1}`: the accuracy is
-- `9/16 + (3/16 + 3/16) / 2 = 3/4`.
example : reconstructionAccuracy
    (.node (edge2 (1 / 4)) (.leaf 0) (edge2 (1 / 4)) (.leaf 1) : Tree (Fin 2) (Fin 2) ℝ)
    (.node (edge2 (1 / 4)) (.leaf 0) (edge2 (1 / 4)) (.leaf 1) : Tree (Fin 2) (Fin 2) ℝ) 0 =
      3 / 4 := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) := (piFinTwoEquiv fun _ => Fin 2).symm
  rw [reconstructionAccuracy_eq_sum, ← e.sum_comp, Fintype.sum_prod_type]
  simp [e, Fin.sum_univ_two, ← prune_eq_bruteLik, prune,
    Cslib.Bioinformatics.Phylogenetics.PhyloCSF.leafData, edge2, stickyKernel_apply,
    Cslib.Bioinformatics.Phylogenetics.Parsimony.fitch]
  norm_num

-- Every taxon of a tree carrying the symmetric model has a change probability from the root, so
-- the accuracy theorem for one taxon applies to every taxon.
example {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] (t : Tree L S ℝ)
    (ht : IsSymmetricModel t) (hlab : leafLabels t = (univ : Finset L).val) (x : L) {α β₀ : S}
    (hβ₀ : β₀ ≠ α) :
    reconstructionAccuracy t (.leaf x : Tree L S ℝ) α =
      1 - ((Fintype.card S : ℝ) - 1) * leafStateProb t x α β₀ :=
  reconstructionAccuracy_leaf_eq t ht hlab x α _ fun _ hβ => leafStateProb_eq_of_ne t ht x hβ hβ₀

-- In `((0, 1), 2)`, Fitch's algorithm on the taxa `0` and `1`, whose paths from the root share an
-- edge, has the mean accuracy of the two taxa.
example : reconstructionAccuracy tree3
    (.node (edge4 0) (.leaf 0) (edge4 0) (.leaf 1) : Tree (Fin 3) (Fin 4) ℝ) 0 =
      (leafStateProb tree3 0 0 0 + leafStateProb tree3 1 0 0) / 2 :=
  reconstructionAccuracy_pair tree3 0 1 _ _ 0

-- For the root state `0`, Fitch's algorithm on the taxon `0` taken twice, on a tree whose root
-- has two leaves labelled `0`, has the accuracy `7 / 10` of the taxon `0`.
example : reconstructionAccuracy cherry
    (.node (edge4 0) (.leaf 0) (edge4 0) (.leaf 0) : Tree (Fin 2) (Fin 4) ℝ) 0 = 7 / 10 := by
  have h := reconstructionAccuracy_pair_eq cherry isSymmetricModel_cherry leafLabels_cherry 0 0
    (edge4 0) (edge4 0) 0 (1 / 10)
    (fun β hβ => by
      rw [cherry, leafStateProb_cherry_left (edge4 _) (edge4 _) (sum_stickyKernel (by simp) _)]
      norm_num [edge4, stickyKernel_apply, Ne.symm hβ])
    (fun β hβ => by
      rw [cherry, leafStateProb_cherry_left (edge4 _) (edge4 _) (sum_stickyKernel (by simp) _)]
      norm_num [edge4, stickyKernel_apply, Ne.symm hβ])
  simp only [Fintype.card_fin] at h
  exact h.trans (by norm_num)

-- A tree with a single leaf: for the root state `0`, Fitch's algorithm on its taxon has accuracy
-- `1`.
example : reconstructionAccuracy (.leaf 0 : Tree (Fin 1) (Fin 4) ℝ)
    (.leaf 0 : Tree (Fin 1) (Fin 4) ℝ) 0 = 1 := by
  rw [reconstructionAccuracy_leaf_eq (.leaf 0) trivial (by decide) 0 0 0 fun β hβ => by
    rw [leafStateProb]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [Finset.mem_filter] at hf
    simp [bruteLik_leaf, Cslib.Bioinformatics.Phylogenetics.PhyloCSF.leafData, hf.2, hβ]]
  simp

-- One state: the cherry with weight `1` on both edges.
private noncomputable def cherry1 : Tree (Fin 2) (Fin 1) ℝ :=
  .node (fun _ _ => 1) (.leaf 0) (fun _ _ => 1) (.leaf 1)

-- For the root state `0`, Fitch's algorithm on both taxa of `cherry1` has accuracy `1`.
example : reconstructionAccuracy cherry1 cherry1 0 = 1 := by
  have hedge : IsSymmetricEdge (fun _ _ => (1 : ℝ) : Fin 1 → Fin 1 → ℝ) :=
    ⟨0, le_rfl, by norm_num, fun a b => by simp [stickyKernel_apply, Subsingleton.elim a b]⟩
  have hm : IsSymmetricModel cherry1 := ⟨hedge, hedge, trivial, trivial⟩
  have h := reconstructionAccuracy_pair_eq cherry1 hm (by decide) 0 1 (fun _ _ => (1 : ℝ))
    (fun _ _ => 1) 0 0 (fun β hβ => absurd (Subsingleton.elim β 0) hβ)
    (fun β hβ => absurd (Subsingleton.elim β 0) hβ)
  simp only [mul_zero, sub_zero] at h
  exact h

end DomainsTest.Biology.Phylogenetics.FitchReconstructionAccuracy

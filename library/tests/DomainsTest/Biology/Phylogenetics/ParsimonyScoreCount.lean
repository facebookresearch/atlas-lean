/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.ParsimonyScoreCount
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the number of binary characters with parsimony score `k`

* For every binary tree on six taxa, Steel's count gives `9`, `18` and `4` characters with scores
  `1`, `2` and `3`.
* A caterpillar on five taxa, `((0, 1), 2, (3, 4))`, built here as an `UnrootedBinaryTree`: its
  alignment `A_1` has one character per edge, `7` in all, and `A_2` has `8` characters.
* On the caterpillar, the character with the leaves `1` and `3` in state `true` has score `2`:
  two edge-disjoint paths joining the two states bound the score from below (the Menger
  characterization), and an extension changing the two pendant edges of `1` and `3` bounds it from
  above. The constant character has score `0`, and every other character has score at least `1`.
-/

namespace DomainsTest.Biology.Phylogenetics.ParsimonyScoreCount

open Domains.Biology.Phylogenetics.ParsimonyScoreCount
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

/-! ## Six taxa: the numbers of the page -/

example (T : UnrootedBinaryTree (Fin 6)) :
    (inducedAlignment T 0 1).card = 9 ∧ (inducedAlignment T 0 2).card = 18 ∧
      (inducedAlignment T 0 3).card = 4 := by
  have h₁ := card_inducedAlignment T 0 (k := 1) le_rfl (by simp)
  have h₂ := card_inducedAlignment T 0 (k := 2) (by norm_num) (by simp)
  have h₃ := card_inducedAlignment T 0 (k := 3) (by norm_num) (by simp)
  simp only [Fintype.card_fin] at h₁ h₂ h₃
  norm_num [Nat.choose] at h₁ h₂ h₃
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃⟩

/-! ## A caterpillar on five taxa -/

/-- The parent of each vertex of the caterpillar `((0, 1), 2, (3, 4))` toward the vertex `7`: the
leaves are `0, …, 4`; the inner vertex `5` carries the cherry `{0, 1}`, the inner vertex `7` the
cherry `{3, 4}`, and the inner vertex `6` the leaf `2`. -/
def caterpillarParent : Fin 8 → Fin 8 := ![5, 5, 6, 7, 7, 6, 7, 7]

/-- The caterpillar: every vertex is joined to its parent. -/
def caterpillarGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v => caterpillarParent u = v

theorem caterpillarGraph_adj (u v : Fin 8) :
    caterpillarGraph.Adj u v ↔ u ≠ v ∧ (caterpillarParent u = v ∨ caterpillarParent v = u) := by
  rw [caterpillarGraph, SimpleGraph.fromRel_adj]

instance instDecidableRelCaterpillarGraphAdj : DecidableRel caterpillarGraph.Adj := fun u v =>
  decidable_of_iff _ (caterpillarGraph_adj u v).symm

theorem caterpillarGraph_degree (v : Fin 8) :
    caterpillarGraph.degree v = if v.val < 5 then 1 else 3 := by
  revert v
  decide

theorem caterpillarGraph_isTree : caterpillarGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hstep : ∀ v, caterpillarGraph.Reachable v (caterpillarParent v) := fun v => by
    by_cases hv : v = caterpillarParent v
    · rw [← hv]
    · exact SimpleGraph.Adj.reachable ((caterpillarGraph_adj _ _).2 ⟨hv, Or.inl rfl⟩)
  have hroot : ∀ v, caterpillarParent (caterpillarParent (caterpillarParent v)) = 7 := by decide
  have hreach : ∀ v, caterpillarGraph.Reachable v 7 := fun v => by
    rw [← hroot v]
    exact (hstep v).trans ((hstep _).trans (hstep _))
  refine ⟨⟨fun u v => (hreach u).trans (hreach v).symm⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    (by decide : caterpillarGraph.edgeFinset.card = 7)]
  simp

/-- The leaf of each taxon: taxon `i` sits at vertex `i`. -/
def caterpillarLabel : Fin 5 → {v : Fin 8 // caterpillarGraph.degree v = 1} :=
  fun i => ⟨i.castLE (by norm_num), by rw [caterpillarGraph_degree]; simp⟩

theorem caterpillarLabel_bijective : Function.Bijective caterpillarLabel := by
  decide

/-- The caterpillar `((0, 1), 2, (3, 4))` as a binary phylogenetic tree on five taxa. -/
noncomputable def caterpillar : UnrootedBinaryTree (Fin 5) where
  V := Fin 8
  G := caterpillarGraph
  label := Equiv.ofBijective caterpillarLabel caterpillarLabel_bijective
  degree_eq_three := by decide
  isTree := caterpillarGraph_isTree

/-- The caterpillar has `7` edges and `7` characters of score `1`, as `2 n - 3` gives. -/
example : (inducedAlignment caterpillar 0 1).card = 7 ∧ Nat.card caterpillar.G.edgeSet = 7 := by
  obtain ⟨h₁, h₂⟩ := card_inducedAlignment_one caterpillar 0
  simp only [Fintype.card_fin] at h₂
  exact ⟨h₁.trans h₂, h₂⟩

/-- The caterpillar has `8` characters of score `2`. -/
example : (inducedAlignment caterpillar 0 2).card = 8 := by
  have h := card_inducedAlignment caterpillar 0 (k := 2) (by norm_num) (by simp)
  simp only [Fintype.card_fin] at h
  norm_num [Nat.choose] at h
  exact_mod_cast h

/-! ## A score on the caterpillar -/

/-- The character with the leaves `1` and `3` in state `true`. -/
def twoLeaves : Fin 5 → Bool := ![false, true, false, true, false]

/-- The walk `0 – 5 – 1` of the caterpillar. -/
def walkA : caterpillarGraph.Walk 0 1 :=
  .cons (show caterpillarGraph.Adj 0 5 by decide)
    (.cons (show caterpillarGraph.Adj 5 1 by decide) .nil)

/-- The walk `4 – 7 – 3` of the caterpillar. -/
def walkB : caterpillarGraph.Walk 4 3 :=
  .cons (show caterpillarGraph.Adj 4 7 by decide)
    (.cons (show caterpillarGraph.Adj 7 3 by decide) .nil)

theorem walkA_walkB_disjoint : ∀ e ∈ walkA.edges, e ∉ walkB.edges := by decide

/-- The path `0 – 5 – 1` joins the leaf `0`, in state `false`, to the leaf `1`, in state `true`. -/
def pathA : StatePath caterpillar twoLeaves where
  start := 0
  finish := 1
  start_state := rfl
  finish_state := rfl
  path := ⟨walkA, .mk' (show walkA.support.Nodup by decide)⟩

/-- The path `4 – 7 – 3` joins the leaf `4`, in state `false`, to the leaf `3`, in state `true`. -/
def pathB : StatePath caterpillar twoLeaves where
  start := 4
  finish := 3
  start_state := rfl
  finish_state := rfl
  path := ⟨walkB, .mk' (show walkB.support.Nodup by decide)⟩

/-- The only edges of the caterpillar whose endpoints differ under the extension of `twoLeaves`
with all inner vertices in state `false` are the pendant edges of `1` and `3`. -/
theorem caterpillar_changed (u v : Fin 8) (h : caterpillarGraph.Adj u v)
    (hc : (![false, true, false, true, false, false, false, false] : Fin 8 → Bool) u ≠
      (![false, true, false, true, false, false, false, false] : Fin 8 → Bool) v) :
    s(u, v) = s(1, 5) ∨ s(u, v) = s(3, 7) := by
  revert u v
  decide

/-- The character `twoLeaves` has score `2` on the caterpillar. -/
example :
    charLength caterpillar.G (fun x => (caterpillar.label x : caterpillar.V)) twoLeaves = 2 := by
  apply le_antisymm
  · -- An extension changing only the pendant edges of `1` and `3`.
    classical
    let g : caterpillar.V → Bool :=
      (![false, true, false, true, false, false, false, false] : Fin 8 → Bool)
    have hg : IsExtension (fun x => (caterpillar.label x : caterpillar.V)) twoLeaves g := by
      intro x
      fin_cases x <;> rfl
    refine (charLength_le_changeNumber caterpillar hg).trans ?_
    rw [changeNumber_eq]
    let v₁ : caterpillar.V := (1 : Fin 8)
    let v₃ : caterpillar.V := (3 : Fin 8)
    let v₅ : caterpillar.V := (5 : Fin 8)
    let v₇ : caterpillar.V := (7 : Fin 8)
    refine (Finset.card_le_card (t := {s(v₁, v₅), s(v₃, v₇)}) fun e he => ?_).trans
      Finset.card_le_two
    obtain ⟨hadj, hch⟩ := Finset.mem_filter.mp he
    have hadj' := SimpleGraph.mem_edgeFinset.mp hadj
    clear he hadj
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact caterpillar_changed u v hadj' hch
  · -- Two edge-disjoint paths joining the two states.
    refine (charLength_eq_max_statePaths caterpillar twoLeaves).2 ⟨![pathA, pathB], ?_⟩
    intro i j hij e hi hj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact walkA_walkB_disjoint e hi hj
    · exact walkA_walkB_disjoint e hj hi
    · exact hij rfl

/-! ## Scores `0` and at least `1` -/

/-- The constant character has score `0` on every tree. -/
example {X : Type} (T : UnrootedBinaryTree X) :
    charLength T.G (fun x => (T.label x : T.V)) (fun _ => false) = 0 := by
  classical
  refine Nat.le_zero.mp ((charLength_le_changeNumber T (g := fun _ => false) fun _ => rfl).trans ?_)
  rw [changeNumber_eq]
  refine (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ => ?_)).le
  induction e using Sym2.ind with
  | _ u v => simp [Changed]

/-- A character taking both states has score at least `1`: a path between two leaves in different
states is a family of one path joining the two states. -/
example {X : Type} (T : UnrootedBinaryTree X) (f : X → Bool) {x y : X} (hx : f x = false)
    (hy : f y = true) : 1 ≤ charLength T.G (fun x => (T.label x : T.V)) f := by
  classical
  obtain ⟨w⟩ := T.isTree.connected.preconnected (T.label x) (T.label y)
  exact (charLength_eq_max_statePaths T f).2
    ⟨![⟨x, y, hx, hy, w.toPath⟩], fun i j hij => absurd (Subsingleton.elim i j) hij⟩

end DomainsTest.Biology.Phylogenetics.ParsimonyScoreCount

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.DisplayGraph
import Mathlib.Combinatorics.SimpleGraph.Star

set_option autoImplicit false

/-!
# Checks for the display graph

The tripod, the unrooted binary phylogenetic tree on three taxa, is the star `K₁,₃`: its centre
`none` is joined to the three leaves `some i`. The display graph of the tripod with itself is
connected, joins the taxon `0` to the centre of the first copy, and has no edge between the two
centres. The tripod is isomorphic to itself, the taxa `0` and `1` form a cherry and a chain of it,
and the pair of two tripods is not reduced. The cherry reduction of `0` and `1` takes the pair of
two tripods to the pair of two one-edge trees on two taxa: the centre becomes the leaf of the new
taxon `0`, and the leaf of the taxon `2` becomes the leaf of the taxon `1`.

On the quartet `01|23`, whose leaves `0` and `1` hang from one internal vertex and whose leaves `2`
and `3` hang from the other, the taxa `0`, `1`, `2`, `3` form a chain in this order, and the taxa
`0`, `2`, `1`, `3` do not.
-/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount SimpleGraph
open Domains.Biology.Phylogenetics.DisplayGraph

namespace DomainsTest.Biology.Phylogenetics.DisplayGraph

-- The tripod: Mathlib's star graph on `Option (Fin 3)` with centre `none`, the taxon `i` labelling
-- the leaf `some i`.
private noncomputable abbrev tripod : UnrootedBinaryTree (Fin 3) where
  V := Option (Fin 3)
  G := starGraph none
  isTree := isTree_starGraph none
  label := Equiv.ofBijective (fun i => ⟨some i, by revert i; decide⟩) (by decide)
  degree_eq_three := by decide

/-- The display graph of the tripod with itself is connected. -/
example : (displayGraph tripod tripod).Connected :=
  displayGraph_connected tripod tripod

/-- In the display graph of the tripod with itself, the taxon `0` is adjacent to the centre of the
first copy. -/
example : (displayGraph tripod tripod).Adj (Sum.inl 0)
    (Sum.inr (Sum.inl
      ⟨none, show (starGraph (none : Option (Fin 3))).degree none ≠ 1 by decide⟩)) := by
  have hadj : (starGraph (none : Option (Fin 3))).Adj (some 0) none :=
    starGraph_adj.2 ⟨Option.some_ne_none 0, Or.inr rfl⟩
  rw [displayGraph_adj]
  refine ⟨Sum.inl_ne_inr, Or.inl ⟨some 0, none, hadj, ?_, ?_⟩⟩
  · rw [ofFst_of_degree_eq_one tripod tripod (by decide)]
    exact congrArg Sum.inl ((Equiv.symm_apply_eq _).2 (Subtype.ext rfl))
  · exact ofFst_of_degree_ne_one tripod tripod (by decide)

/-- The two centres of the display graph of the tripod with itself are not adjacent. -/
example : ¬ (displayGraph tripod tripod).Adj
    (Sum.inr (Sum.inl
      ⟨none, show (starGraph (none : Option (Fin 3))).degree none ≠ 1 by decide⟩))
    (Sum.inr (Sum.inr
      ⟨none, show (starGraph (none : Option (Fin 3))).degree none ≠ 1 by decide⟩)) :=
  not_displayGraph_adj_fst_snd tripod tripod _ _

-- The centre of the tripod.
private def tripodCentre : tripod.V := show Option (Fin 3) from none

-- The leaf labelled `i` is adjacent to the centre.
private theorem tripod_adj_centre (i : Fin 3) : tripod.G.Adj (tripod.label i) tripodCentre :=
  show (starGraph (none : Option (Fin 3))).Adj (some i) none from
    starGraph_adj.2 ⟨Option.some_ne_none i, Or.inr rfl⟩

/-- The tripod is isomorphic to itself, as a tree with labelled leaves. -/
example : tripod.Iso tripod := ⟨Iso.refl, fun _ => rfl⟩

/-- The taxa `0` and `1` form a cherry of the tripod. -/
example : IsCherry tripod 0 1 :=
  (isCherry_iff _ _ _).2 ⟨by decide, tripodCentre, tripod_adj_centre 0, tripod_adj_centre 1⟩

/-- The taxa `0` and `1` form a chain of the tripod. -/
example : IsLeafChain tripod ![0, 1] :=
  (isLeafChain_iff _ _).2 ⟨le_rfl, by decide, fun _ => tripodCentre, fun _ => tripod_adj_centre _,
    fun _ _ _ => Or.inr rfl, fun _ _ hi₁ hi₂ _ _ _ => absurd hi₂ (by omega),
    fun _ _ _ _ _ _ => rfl⟩

/-- The pair of two tripods is not reduced. -/
example : ¬ IsReducedPair tripod tripod := fun h =>
  ((isReducedPair_iff _ _).1 h).1 0 1
    ⟨(isCherry_iff _ _ _).2 ⟨by decide, tripodCentre, tripod_adj_centre 0, tripod_adj_centre 1⟩,
      (isCherry_iff _ _ _).2 ⟨by decide, tripodCentre, tripod_adj_centre 0, tripod_adj_centre 1⟩⟩

-- The one-edge tree on two taxa: the complete graph on `Fin 2`, the taxon `i` labelling the
-- vertex `i`.
private noncomputable abbrev edge2 : UnrootedBinaryTree (Fin 2) where
  V := Fin 2
  G := ⊤
  isTree := pathGraph_two_eq_top ▸ isTree_pathGraph_add_one 1
  label := Equiv.ofBijective (fun i => ⟨i, by revert i; decide⟩) (by decide)
  degree_eq_three := by decide

-- The images of the taxa of the one-edge tree: the new taxon `0` goes to the centre, the taxon `1`
-- to the leaf of the taxon `2`.
private def σ : Fin 2 → Option (Fin 3) := ![none, some 2]

private theorem σ_injective : Function.Injective σ := by decide

-- Paths in the star between the centre and a leaf, or from a vertex to itself.
private theorem star_path_support {a b : Option (Fin 3)} (ha : a = none ∨ a = some 2)
    (hb : b = none ∨ b = some 2) (q : (starGraph (none : Option (Fin 3))).Walk a b)
    (hq : q.IsPath) : ∀ v ∈ q.support, v = none ∨ v = some 2 := by
  have hT := isTree_starGraph (none : Option (Fin 3))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · obtain rfl := Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hq); simp
  · have hadj : (starGraph (none : Option (Fin 3))).Adj none (some 2) := by simp
    have := (hT.isAcyclic.subsingleton_path _ _).elim ⟨q, hq⟩ ⟨Walk.cons hadj Walk.nil, by simp⟩
    have hq' : q = Walk.cons hadj Walk.nil := congrArg Subtype.val this
    subst hq'
    simp
  · have hadj : (starGraph (none : Option (Fin 3))).Adj (some 2) none := by simp
    have := (hT.isAcyclic.subsingleton_path _ _).elim ⟨q, hq⟩ ⟨Walk.cons hadj Walk.nil, by simp⟩
    have hq' : q = Walk.cons hadj Walk.nil := congrArg Subtype.val this
    subst hq'
    simp
  · obtain rfl := Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hq); simp

private theorem span_eq : spanVertices tripod (Set.range σ) = {none, some 2} := by
  ext v
  rw [mem_spanVertices]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, q, hq, hv⟩
    have hi : σ i = none ∨ σ i = some 2 := by fin_cases i <;> simp [σ]
    have hj : σ j = none ∨ σ j = some 2 := by fin_cases j <;> simp [σ]
    exact star_path_support hi hj q hq v hv
  · rintro (rfl | rfl)
    · exact ⟨none, ⟨0, rfl⟩, none, ⟨0, rfl⟩, Walk.nil, by simp, by simp⟩
    · exact ⟨some 2, ⟨1, rfl⟩, some 2, ⟨1, rfl⟩, Walk.nil, by simp, by simp⟩

private theorem isSuppressedSpan_tripod : IsSuppressedSpan tripod edge2 σ := by
  refine (isSuppressedSpan_iff _ _ _).2 ⟨σ, σ_injective, fun x' => rfl, ?_, ?_⟩
  · rw [span_eq]
    ext v
    simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨hv, h3⟩)
      · exact h
      · exfalso
        rcases hv with rfl | rfl
        · have : {w | (starGraph (none : Option (Fin 3))).Adj none w ∧ (w = none ∨ w = some 2)} =
              {some 2} := by
            ext w; fin_cases w <;> simp
          change 3 ≤ Set.ncard {w | (starGraph (none : Option (Fin 3))).Adj none w ∧
            (w = none ∨ w = some 2)} at h3
          rw [this, Set.ncard_singleton] at h3
          omega
        · have : {w | (starGraph (none : Option (Fin 3))).Adj (some 2) w ∧
              (w = none ∨ w = some 2)} = {none} := by
            ext w; fin_cases w <;> simp
          change 3 ≤ Set.ncard {w | (starGraph (none : Option (Fin 3))).Adj (some 2) w ∧
            (w = none ∨ w = some 2)} at h3
          rw [this, Set.ncard_singleton] at h3
          omega
  · intro u v
    constructor
    · intro huv
      have hne : u ≠ v := (⊤ : SimpleGraph (Fin 2)).ne_of_adj huv
      have hadj : (starGraph (none : Option (Fin 3))).Adj (σ u) (σ v) := by
        fin_cases u <;> fin_cases v <;> simp_all [σ]
      refine ⟨Walk.cons hadj Walk.nil, by simp [hadj.ne], by simp, fun i hi hi' => ?_⟩
      simp at hi'
      omega
    · rintro ⟨q, hq, hlen, -⟩
      change u ≠ v
      rintro rfl
      obtain rfl := Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hq)
      simp at hlen

-- The taxa of the one-edge tree other than the new taxon `0`, and those of the tripod other than
-- `0` and `1`.
private def e : {x' : Fin 2 // x' ≠ 0} ≃ {z : Fin 3 // z ≠ 0 ∧ z ≠ 1} where
  toFun _ := ⟨2, by decide⟩
  invFun _ := ⟨1, by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- The cherry reduction of the taxa `0` and `1`, with the new taxon `0`, takes the pair of two
tripods to the pair of two one-edge trees on two taxa. -/
example : ReductionStep ⟨Fin 3, tripod, tripod⟩ ⟨Fin 2, edge2, edge2⟩ := by
  have hadj : ∀ i : Fin 3, tripod.G.Adj (tripod.label i) (show Option (Fin 3) from none) :=
    fun i => show (starGraph (none : Option (Fin 3))).Adj (some i) none from
      starGraph_adj.2 ⟨Option.some_ne_none i, Or.inr rfl⟩
  refine ReductionStep.cherry 0 1 (show Option (Fin 3) from none)
    (show Option (Fin 3) from none) 0 e
    σ σ (by decide) (hadj 0) (hadj 1) (hadj 0) (hadj 1) ⟨rfl, rfl⟩ ?_
    isSuppressedSpan_tripod isSuppressedSpan_tripod
  intro x' hx'
  have : x' = 1 := by fin_cases x' <;> simp_all
  subst this
  exact ⟨rfl, rfl⟩

-- The quartet `01|23` on the vertices `Fin 6`: the leaves `0` and `1` hang from the vertex `4`, the
-- leaves `2` and `3` from the vertex `5`, and `4` is joined to `5`.
private def quartetArcs : List (Fin 6 × Fin 6) := [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5)]

private def quartetGraph : SimpleGraph (Fin 6) where
  Adj a b := (a, b) ∈ quartetArcs ∨ (b, a) ∈ quartetArcs
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel quartetGraph.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ quartetArcs ∨ (b, a) ∈ quartetArcs))

private theorem quartetGraph_isTree : quartetGraph.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨(connected_iff_exists_forall_reachable _).2 ⟨4, fun w => ?_⟩, ?_⟩
  · have h45 : quartetGraph.Adj 4 5 := by decide
    fin_cases w
    · exact (show quartetGraph.Adj 4 0 by decide).reachable
    · exact (show quartetGraph.Adj 4 1 by decide).reachable
    · exact h45.reachable.trans (show quartetGraph.Adj 5 2 by decide).reachable
    · exact h45.reachable.trans (show quartetGraph.Adj 5 3 by decide).reachable
    · exact Reachable.refl _
    · exact h45.reachable
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    decide

private noncomputable abbrev quartet : UnrootedBinaryTree (Fin 4) where
  V := Fin 6
  G := quartetGraph
  isTree := quartetGraph_isTree
  label := Equiv.ofBijective (fun i => ⟨Fin.castLE (by decide) i, by revert i; decide⟩) (by decide)
  degree_eq_three := by decide

/-- The taxa `0`, `1`, `2` and `3`, in this order, form a chain of the quartet `01|23`. -/
example : IsLeafChain quartet ![0, 1, 2, 3] :=
  -- The parents of their leaves are `4`, `4`, `5` and `5`.
  (isLeafChain_iff _ _).2 ⟨by decide, by decide, (![4, 4, 5, 5] : Fin 4 → Fin 6), by decide,
    by decide, by decide, by decide⟩

/-- The taxa `0`, `2`, `1` and `3`, in this order, do not form a chain of the quartet `01|23`. -/
example : ¬ IsLeafChain quartet ![0, 2, 1, 3] := by
  -- The parents of their leaves are `4`, `5`, `4` and `5`: the first and the third are equal, and
  -- the second, between them, differs.
  rw [isLeafChain_iff]
  rintro ⟨-, -, p, hadj, -, -, hrun⟩
  have hp : ∀ i, p i = (![4, 5, 4, 5] : Fin 4 → Fin 6) i := by
    intro i
    have h := hadj i
    revert h
    generalize p i = v
    revert v
    fin_cases i <;> decide
  have e0 : p 0 = (4 : Fin 6) := hp 0
  have e1 : p 1 = (5 : Fin 6) := hp 1
  have e2 : p 2 = (4 : Fin 6) := hp 2
  have h := hrun 0 2 1 (by decide) (by decide) (e0.trans e2.symm)
  rw [e1, e0] at h
  exact absurd h (by decide)

end DomainsTest.Biology.Phylogenetics.DisplayGraph

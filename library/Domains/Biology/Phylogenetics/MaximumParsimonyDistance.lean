/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge
public import CSLibExt.Biology.ComputationalBiology.RootedSPRAgreementForestDefs
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
public import Domains.Biology.ComputationalBiology.TBRDistanceShared
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Dist
import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthScore
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The maximum parsimony distance between unrooted binary phylogenetic trees

A character on a finite set of taxa $X$ gives each taxon a state. Its parsimony score
$l_\chi(T)$ on a phylogenetic tree $T$ is the least number of edges of $T$ whose two ends get
different states, over all assignments of states to the vertices of $T$ that give each leaf the
state of its taxon (`charLength`). The maximum parsimony distance $d_{MP}(T_1, T_2)$ is the
largest difference $|l_\chi(T_1) - l_\chi(T_2)|$ over all characters $\chi$. A character taking
$r$ states is convex on $T$ when $l_\chi(T) = r - 1$.

## Main definitions

* `mpDist`: the maximum parsimony distance between two unrooted binary phylogenetic trees.
* `IsConvex`: a character is convex on a tree.
* `IsSPRStep`, `sprDist`: one unrooted subtree prune and regraft (SPR) operation, and the
  unrooted SPR distance between unrooted binary phylogenetic trees.

## Main results

For unrooted binary phylogenetic trees $T_1$, $T_2$, $T_3$ on a finite set of $n$ taxa:

* `isGreatest_mpDist`: $d_{MP}(T_1, T_2)$ is the greatest value of
  $|l_\chi(T_1) - l_\chi(T_2)|$ over characters with any set of states.
* `mpDist_metric`: $d_{MP}$ vanishes exactly on isomorphic trees, is symmetric and satisfies the
  triangle inequality.
* `exists_isConvex_dist_le`: for a character $\chi$ with $l_\chi(T_2) \le l_\chi(T_1)$, some
  character with at least as many states is convex on $T_2$ and has a difference of scores at
  least that of $\chi$.
* `exists_isConvex_dist_eq_mpDist`: $d_{MP}(T_1, T_2)$ is attained by a character convex on $T_1$
  or on $T_2$.
* `mpDist_le`: $d_{MP}(T_1, T_2) \le n - 2\sqrt n + 1$.

## Implementation notes

* The trees are the unrooted binary phylogenetic trees `UnrootedBinaryTree`, taken up to
  label-preserving isomorphism; the source works with rooted or unrooted phylogenetic trees that
  need not be binary.
* These statements are for unrooted binary trees only. The ATLAS roadmap page *The maximum
  parsimony distance is a metric bounded by the SPR distance* states its items 1, 2 and 4 for
  phylogenetic trees, rooted or unrooted, that need not be binary.
* `mpDist` takes the maximum over the characters whose states are taxa (`X → X`);
  `isGreatest_mpDist` states that it is the maximum over characters with any set of states.
* `mpDist_def`, `isConvex_iff`, `isSPRStep_iff` and `sprDist_def` unfold the four definitions.
* `IsSPRStep` is stated, as `IsTBRStep` and `IsRSPRStep` are, by split and restriction
  conditions: a set of taxa $A$ that is a side of an edge of both trees, the same quartets on
  distinct taxa outside $A$, and the same quartets $ab|cd$ for distinct $a, b, c \in A$ and
  $d \notin A$.
* `IsRSPRStep`, the rooted SPR operation, acts on rooted binary trees written as unrooted binary
  trees with one more taxon $\rho$ whose leaf hangs from the root; it never prunes the side
  holding $\rho$, and it compares the quartets that contain $\rho$. The source compares the
  unrooted and rooted SPR distances in its Theorem 3.11, stated as `mpDist_rooted_le_rsprDist`.
* `exists_isConvex_dist_le` states the first sentence of the source's Theorem 3.6 with the
  hypothesis $l_\chi(T_2) \le l_\chi(T_1)$ and without the hypothesis that $\chi$ is convex on
  neither tree; the source states that sentence for characters convex on neither tree and without
  the hypothesis $l_\chi(T_2) \le l_\chi(T_1)$.
* The SPR bounds, the rooted case and the failure of a fixed number of states are stated in
  `WantedExt.Biology.Phylogenetics.MaximumParsimonyDistanceWanted`.

## References

* M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
  arXiv:1402.1553v1, 2014.
* The ATLAS roadmap page *The maximum parsimony distance is a metric bounded by the SPR distance*
  (item 2, the statement of `exists_isConvex_dist_le`).
-/

public section

namespace Domains.Biology.Phylogenetics.MaximumParsimonyDistance

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Bioinformatics.Phylogenetics.TreeBridge (reachable_deleteEdges_iff_dist_lt)
open Cslib.Bioinformatics.Phylogenetics.BranchLengthScore (edgeSide_mem_edgeSplits)

-- `ℓ[T] χ` is the parsimony score of the character `χ` on the tree `T`: the length
-- `charLength` on the graph of `T`, with the leaves of `T` as the labelled vertices.
local notation "ℓ[" T "]" =>
  charLength (UnrootedBinaryTree.G T) (fun x => Subtype.val (UnrootedBinaryTree.label T x))

variable {X S S' : Type}

/-! ### Parsimony scores on unrooted binary trees -/

section Score

/-- Every unrooted binary phylogenetic tree has at least one taxon. -/
private theorem nonempty_of_unrootedBinaryTree (T : UnrootedBinaryTree X) : Nonempty X := by
  have : Nonempty T.V := T.isTree.connected.nonempty
  by_cases hV : Nontrivial T.V
  · obtain ⟨v, hv⟩ := T.isTree.exists_vert_degree_one_of_nontrivial
    exact ⟨T.label.symm ⟨v, hv⟩⟩
  · rw [not_nontrivial_iff_subsingleton] at hV
    obtain ⟨v⟩ := ‹Nonempty T.V›
    have h0 : T.G.degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun w hw =>
        ((T.G.mem_neighborFinset v w).mp hw).ne (Subsingleton.elim v w)
    have := T.degree_eq_three v (by omega)
    omega

/-- The taxa of an unrooted binary phylogenetic tree form a finite set. -/
private theorem finite_of_unrootedBinaryTree (T : UnrootedBinaryTree X) : Finite X :=
  Finite.of_injective _ (Subtype.val_injective.comp T.label.injective)

private theorem exists_isExtension (T : UnrootedBinaryTree X) (χ : X → S) :
    ∃ σ : T.V → S, IsExtension (fun x => (T.label x).1) χ σ := by
  classical
  obtain ⟨x₀⟩ := nonempty_of_unrootedBinaryTree T
  refine ⟨fun v => if h : T.G.degree v = 1 then χ (T.label.symm ⟨v, h⟩) else χ x₀, fun x => ?_⟩
  simp [(T.label x).2]

/-- Some extension of `χ` attains the parsimony score. -/
private theorem exists_changeNumber_eq (T : UnrootedBinaryTree X) (χ : X → S) :
    ∃ σ : T.V → S, IsExtension (fun x => (T.label x).1) χ σ ∧ changeNumber T.G σ = ℓ[T] χ := by
  obtain ⟨σ₀, h₀⟩ := exists_isExtension T χ
  exact Nat.sInf_mem (s := {c | ∃ σ : T.V → S, IsExtension (fun x => (T.label x).1) χ σ ∧
    changeNumber T.G σ = c}) ⟨_, σ₀, h₀, rfl⟩

/-- An extension with at most `c` changes bounds the length by `c`. -/
private theorem charLength_le_of_exists {V : Type} [Fintype V] {G : SimpleGraph V} {ℓ : X → V}
    {χ : X → S} {c : ℕ} (h : ∃ σ, IsExtension ℓ χ σ ∧ changeNumber G σ ≤ c) :
    charLength G ℓ χ ≤ c := by
  obtain ⟨σ, hσ, hc⟩ := h
  exact (Nat.sInf_le ⟨σ, hσ, rfl⟩ : charLength G ℓ χ ≤ _).trans hc

private theorem changed_mk {V : Type} (σ : V → S) (u v : V) : Changed σ s(u, v) ↔ σ u ≠ σ v :=
  Iff.rfl

/-- The changing number counts the changed edges of the graph. -/
private theorem changeNumber_eq_ncard {V : Type} [Fintype V] (G : SimpleGraph V) (σ : V → S) :
    changeNumber G σ = (G.edgeSet ∩ {e | Changed σ e}).ncard := by
  classical
  unfold changeNumber
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

/-- Merging states does not increase the parsimony score. -/
private theorem charLength_comp_le (T : UnrootedBinaryTree X) (φ : S' → S) (ψ : X → S') :
    ℓ[T] (φ ∘ ψ) ≤ ℓ[T] ψ := by
  obtain ⟨σ, hσ, hσl⟩ := exists_changeNumber_eq T ψ
  rw [← hσl]
  refine charLength_le_of_exists ⟨φ ∘ σ, fun x => by simp [hσ x], ?_⟩
  rw [changeNumber_eq_ncard, changeNumber_eq_ncard]
  refine Set.ncard_le_ncard (fun e he => ⟨he.1, ?_⟩)
  have h2 := he.2
  induction e using Sym2.ind with
  | mk u v =>
    simp only [Set.mem_ofPred_eq, changed_mk, Function.comp_apply] at h2 ⊢
    exact fun h => h2 (by simp [h])

/-- Isomorphic trees give every character the same parsimony score (one inequality). -/
private theorem charLength_le_of_iso {T T' : UnrootedBinaryTree X} (h : T.Iso T') (χ : X → S) :
    ℓ[T'] χ ≤ ℓ[T] χ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨σ, hσ, hσl⟩ := exists_changeNumber_eq T χ
  rw [← hσl]
  have hext : IsExtension (fun x => (T'.label x).1) χ (σ ∘ e.symm) := fun x => by
    simp only [Function.comp_apply, ← he x, RelIso.symm_apply_apply]
    exact hσ x
  refine charLength_le_of_exists ⟨_, hext, ?_⟩
  rw [changeNumber_eq_ncard, changeNumber_eq_ncard]
  refine Set.ncard_le_ncard_of_injOn (Sym2.map e.symm) (fun f hf => ?_)
    (Sym2.map.injective e.symm.injective).injOn
  obtain ⟨hf1, hf2⟩ := hf
  induction f using Sym2.ind with
  | mk u v =>
    simp only [Set.mem_ofPred_eq, changed_mk, Function.comp_apply, Sym2.map_mk,
      SimpleGraph.mem_edgeSet, Set.mem_inter_iff] at hf1 hf2 ⊢
    exact ⟨e.symm.map_adj_iff.mpr hf1, hf2⟩

private theorem iso_symm {T T' : UnrootedBinaryTree X} (h : T.Iso T') : T'.Iso T := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x => by rw [← he x, RelIso.symm_apply_apply]⟩

private theorem charLength_eq_of_iso {T T' : UnrootedBinaryTree X} (h : T.Iso T') (χ : X → S) :
    ℓ[T] χ = ℓ[T'] χ :=
  le_antisymm (charLength_le_of_iso (iso_symm h) χ) (charLength_le_of_iso h χ)

/-! ### Edges left unchanged by an extension -/

/-- An extension agrees at the two ends of any path that avoids the edges it changes. -/
private theorem eq_of_reachable_unchanged {V : Type} {G : SimpleGraph V} {σ : V → S} {u w : V}
    (h : (G.deleteEdges {e | Changed σ e}).Reachable u w) : σ u = σ w := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => rfl
  | cons hadj _ ih =>
    rw [SimpleGraph.deleteEdges_adj] at hadj
    have h2 : ¬ Changed σ s(_, _) := hadj.2
    rw [changed_mk, not_not] at h2
    exact h2.trans ih

/-- Deleting the `k` edges that an extension changes splits a tree into `k + 1` components. -/
private theorem card_connectedComponent_unchanged (T : UnrootedBinaryTree X) (σ : T.V → S) :
    Nat.card (T.G.deleteEdges {e | Changed σ e}).ConnectedComponent =
      changeNumber T.G σ + 1 := by
  have hac := T.isTree.isAcyclic.anti (SimpleGraph.deleteEdges_le (G := T.G) {e | Changed σ e})
  have h1 := hac.ncard_edgeSet_add_card_connectedComponent
  have h2 := T.isTree.ncard_edgeSet_add_one
  have h3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard T.G.edgeSet {e | Changed σ e}
  rw [SimpleGraph.edgeSet_deleteEdges] at h1
  rw [changeNumber_eq_ncard]
  omega

/-- A character is the composite of two maps: the map sending each taxon to the component of its
leaf once the edges that an extension `σ` changes are deleted, and the state of `σ` on that
component. -/
private theorem comp_spec (T : UnrootedBinaryTree X) {χ : X → S} {σ : T.V → S}
    (hσ : IsExtension (fun x => (T.label x).1) χ σ) :
    χ = (SimpleGraph.ConnectedComponent.lift σ fun _ _ p _ => eq_of_reachable_unchanged
      p.reachable) ∘ fun x => (T.G.deleteEdges {e | Changed σ e}).connectedComponentMk
        (T.label x).1 :=
  funext fun x => (hσ x).symm

/-- A character taking `r` states scores at least `r - 1` on a tree. -/
private theorem ncard_range_le_charLength_add_one (T : UnrootedBinaryTree X) (χ : X → S) :
    (Set.range χ).ncard ≤ ℓ[T] χ + 1 := by
  obtain ⟨σ, hσ, hσl⟩ := exists_changeNumber_eq T χ
  have := finite_of_unrootedBinaryTree T
  rw [← hσl, ← card_connectedComponent_unchanged T σ, comp_spec T hσ, Set.range_comp]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_card _)

end Score

/-! ### Splits and two-state characters -/

section Splits

variable [Fintype X] [DecidableEq X]

/-- The two-state character of an edge split scores at most one. -/
private theorem charLength_split_le_one (T : UnrootedBinaryTree X) {A : Finset X}
    (hA : A ∈ edgeSplits T) : ℓ[T] (fun x => decide (x ∈ A)) ≤ 1 := by
  classical
  obtain ⟨⟨p, v⟩, hpv, rfl⟩ := Finset.mem_image.mp hA
  have hpv : T.G.Adj p v := (Finset.mem_filter.mp hpv).2
  refine charLength_le_of_exists
    ⟨fun w => decide ((T.G.deleteEdges {s(v, p)}).Reachable w v), fun x => ?_, ?_⟩
  · simp only [edgeSide, Finset.mem_filter, Finset.mem_univ, true_and]
    exact decide_eq_decide.mpr (reachable_deleteEdges_iff_dist_lt T.isTree hpv.symm _)
  · rw [changeNumber_eq_ncard]
    refine (Set.ncard_le_ncard (t := {s(v, p)}) fun e he => ?_).trans (Set.ncard_singleton _).le
    obtain ⟨he1, he2⟩ := he
    induction e using Sym2.ind with
    | mk a b =>
      by_contra hne
      have hab : (T.G.deleteEdges {s(v, p)}).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨he1, hne⟩
      exact he2 (decide_eq_decide.mpr ⟨fun h => hab.symm.reachable.trans h,
        fun h => hab.reachable.trans h⟩)

/-- A non-constant two-state character scoring at most one is the character of an edge split. -/
private theorem mem_edgeSplits_of_charLength_le_one (T : UnrootedBinaryTree X) (χ : X → Bool)
    (h : ℓ[T] χ ≤ 1) {x y : X} (hxy : χ x ≠ χ y) : charSplit χ ∈ edgeSplits T := by
  classical
  obtain ⟨σ, hσ, hσl⟩ := exists_changeNumber_eq T χ
  rw [← hσl, changeNumber_eq_ncard] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · exfalso
    have hC0 := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
    apply hxy
    rw [← hσ x, ← hσ y]
    refine eq_of_reachable_unchanged ((T.isTree.connected _ _).mono fun a b hab =>
      SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun hch => ?_⟩)
    have hmem : s(a, b) ∈ T.G.edgeSet ∩ {e | Changed σ e} := ⟨hab, hch⟩
    rw [hC0] at hmem
    exact hmem
  · obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
    have hemem : e ∈ T.G.edgeSet ∩ {e | Changed σ e} := he ▸ Set.mem_singleton e
    induction e using Sym2.ind with
    | mk p v =>
      obtain ⟨hpv, hch⟩ := hemem
      rw [SimpleGraph.mem_edgeSet] at hpv
      have hch' : σ p ≠ σ v := hch
      have honly : ∀ a b, T.G.Adj a b → s(a, b) ≠ s(p, v) → σ a = σ b := by
        intro a b hab hne
        by_contra hab'
        have hmem : s(a, b) ∈ T.G.edgeSet ∩ {e | Changed σ e} := ⟨hab, hab'⟩
        rw [he] at hmem
        exact hne hmem
      have hsub : ∀ {a b : T.V}, (T.G.deleteEdges {s(p, v)}).Adj a b →
          (T.G.deleteEdges {e | Changed σ e}).Adj a b := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab ⊢
        exact ⟨hab.1, fun hc => hc (honly a b hab.1 hab.2)⟩
      have hv' : ∀ w, T.G.dist w v < T.G.dist w p → σ w = σ v := by
        intro w hw
        have hr := (reachable_deleteEdges_iff_dist_lt T.isTree hpv.symm w).mpr hw
        rw [Sym2.eq_swap] at hr
        exact eq_of_reachable_unchanged (hr.mono fun _ _ => hsub)
      have hp' : ∀ w, T.G.dist w p < T.G.dist w v → σ w = σ p := fun w hw =>
        eq_of_reachable_unchanged
          (((reachable_deleteEdges_iff_dist_lt T.isTree hpv w).mpr hw).mono fun _ _ => hsub)
      have key : ∀ z : X, χ z = σ v ↔ T.G.dist (T.label z).1 v < T.G.dist (T.label z).1 p := by
        intro z
        have hz : σ (T.label z).1 = χ z := hσ z
        rw [← hz]
        rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label z).1 hpv with hd | hd
        · rw [hv' _ (by omega)]
          simp only [true_iff]
          omega
        · rw [hp' _ (by omega)]
          simp only [hch', false_iff, not_lt]
          omega
      cases hvb : σ v
      · convert edgeSide_mem_edgeSplits T hpv.symm using 1
        ext z
        have hk := key z
        have hne := T.isTree.dist_ne_of_adj (T.label z).1 hpv
        simp only [charSplit, edgeSide, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hvb] at hk
        cases hz : χ z
        · rw [hz] at hk
          simp only [true_iff] at hk
          simp only [Bool.false_eq_true, false_iff, not_lt]
          omega
        · rw [hz] at hk
          simp only [Bool.true_eq_false, false_iff, not_lt] at hk
          simp only [true_iff]
          omega
      · convert edgeSide_mem_edgeSplits T hpv using 1
        ext z
        have hk := key z
        rw [hvb] at hk
        simp only [charSplit, edgeSide, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk

end Splits

/-! ### Relabelling states -/

/-- Relabelling the states of a character by representative taxa keeps its parsimony score. -/
private theorem charLength_invFun_comp (T : UnrootedBinaryTree X) [Nonempty X] (χ : X → S) :
    ℓ[T] (Function.invFun χ ∘ χ) = ℓ[T] χ := by
  refine le_antisymm (charLength_comp_le T _ χ) ?_
  have h : χ ∘ (Function.invFun χ ∘ χ) = χ := funext fun x => Function.invFun_eq ⟨x, rfl⟩
  calc ℓ[T] χ = ℓ[T] (χ ∘ (Function.invFun χ ∘ χ)) := by rw [h]
    _ ≤ _ := charLength_comp_le T χ _

/-- Relabelling the states of a character by representative taxa keeps its number of states. -/
private theorem ncard_range_invFun_comp [Finite X] [Nonempty X] (χ : X → S) :
    (Set.range (Function.invFun χ ∘ χ)).ncard = (Set.range χ).ncard := by
  refine le_antisymm ?_ ?_
  · rw [Set.range_comp]
    exact Set.ncard_image_le (Set.toFinite _)
  · have h : χ ∘ (Function.invFun χ ∘ χ) = χ := funext fun x => Function.invFun_eq ⟨x, rfl⟩
    calc (Set.range χ).ncard = (Set.range (χ ∘ (Function.invFun χ ∘ χ))).ncard := by rw [h]
      _ ≤ _ := by
        rw [Set.range_comp]
        exact Set.ncard_image_le (Set.toFinite _)

/-! ### Convex characters -/

/-- **Convex character on a phylogenetic tree.** A character $\chi : X \to C$ is convex on an
unrooted binary phylogenetic tree $T$ when $l_\chi(T) + 1 = r$, that is $l_\chi(T) = r - 1$,
where $r$ is the number of states that $\chi$ takes and $l_\chi(T)$ is its parsimony score on
$T$: the least number of edges of $T$ whose two ends get different states, over all assignments
of states to the vertices of $T$ that give each leaf the state of its taxon.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Section 2, which defines convexity on phylogenetic trees, rooted or
unrooted, that need not be binary. -/
def IsConvex (T : UnrootedBinaryTree X) (χ : X → S) : Prop :=
  ℓ[T] χ + 1 = (Set.range χ).ncard

-- The defining property of `IsConvex`.
theorem isConvex_iff (T : UnrootedBinaryTree X) (χ : X → S) :
    IsConvex T χ ↔ ℓ[T] χ + 1 = (Set.range χ).ncard := by
  rw [IsConvex]

/-- Every character `χ` is `φ ∘ f` for some map `φ` and some character `f : X → X` with the same
score as `χ` on `T` that takes exactly one more state than that score. -/
private theorem exists_convex_refinement (T : UnrootedBinaryTree X) (χ : X → S) :
    ∃ f : X → X, (∃ φ : X → S, χ = φ ∘ f) ∧ ℓ[T] f = ℓ[T] χ ∧
      (Set.range f).ncard = ℓ[T] χ + 1 := by
  classical
  obtain ⟨σ, hσ, hσl⟩ := exists_changeNumber_eq T χ
  have hX := nonempty_of_unrootedBinaryTree T
  have := finite_of_unrootedBinaryTree T
  have x₀ : X := Classical.choice hX
  set H := T.G.deleteEdges {e | Changed σ e} with hH
  let comp : X → H.ConnectedComponent := fun x => H.connectedComponentMk (T.label x).1
  set φ : H.ConnectedComponent → S :=
    SimpleGraph.ConnectedComponent.lift σ fun _ _ p _ => eq_of_reachable_unchanged p.reachable
    with hφ
  have hχ : χ = φ ∘ comp := comp_spec T hσ
  -- adjacent vertices with the same state lie in one component
  have hsame : ∀ {a b : T.V}, T.G.Adj a b → σ a = σ b →
      H.connectedComponentMk a = H.connectedComponentMk b := by
    intro a b hab he
    have hadj : H.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun h => h he⟩
    exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  have hle : ℓ[T] comp ≤ ℓ[T] χ := by
    rw [← hσl]
    refine charLength_le_of_exists ⟨H.connectedComponentMk, fun x => rfl, ?_⟩
    rw [changeNumber_eq_ncard, changeNumber_eq_ncard]
    refine Set.ncard_le_ncard fun e he => ⟨he.1, ?_⟩
    obtain ⟨he1, he2⟩ := he
    induction e using Sym2.ind with
    | mk a b => exact fun hab => he2 (hsame he1 hab)
  have hge : ℓ[T] χ ≤ ℓ[T] comp := by
    rw [hχ]
    exact charLength_comp_le T φ comp
  -- every component holds a leaf, by optimality of `σ`
  have hsurj : Function.Surjective comp := by
    by_contra hns
    obtain ⟨c, hc⟩ := not_forall.mp hns
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u₀ =>
    have hc' : ∀ x, H.connectedComponentMk (T.label x).1 ≠ H.connectedComponentMk u₀ :=
      fun x hx => hc ⟨x, hx⟩
    have hcross : ∀ (a b : T.V) (_ : T.G.Walk a b),
        H.connectedComponentMk a = H.connectedComponentMk u₀ →
        H.connectedComponentMk b ≠ H.connectedComponentMk u₀ →
        ∃ u w, T.G.Adj u w ∧ H.connectedComponentMk u = H.connectedComponentMk u₀ ∧
          H.connectedComponentMk w ≠ H.connectedComponentMk u₀ := by
      intro a b q
      induction q with
      | nil => exact fun h1 h2 => absurd h1 h2
      | @cons a' m' b' hadj _ ih =>
        intro h1 h2
        by_cases hm : H.connectedComponentMk m' = H.connectedComponentMk u₀
        · exact ih hm h2
        · exact ⟨_, _, hadj, h1, hm⟩
    obtain ⟨q⟩ := T.isTree.connected u₀ (T.label x₀).1
    obtain ⟨u, w, huw, hu, hw⟩ := hcross _ _ q rfl (hc' x₀)
    have hσuw : σ u ≠ σ w := fun he => hw (hu ▸ (hsame huw he).symm)
    set σ' : T.V → S := fun v =>
      if H.connectedComponentMk v = H.connectedComponentMk u₀ then σ w else σ v with hσ'
    have hext : IsExtension (fun x => (T.label x).1) χ σ' := fun x => by
      simp only [hσ', hc' x]
      exact hσ x
    have hlt : changeNumber T.G σ' < changeNumber T.G σ := by
      rw [changeNumber_eq_ncard, changeNumber_eq_ncard]
      refine Set.ncard_lt_ncard ⟨fun e he => ⟨he.1, ?_⟩, fun hsub => ?_⟩
      · obtain ⟨he1, he2⟩ := he
        induction e using Sym2.ind with
        | mk a b =>
          have hab : T.G.Adj a b := he1
          change σ' a ≠ σ' b at he2
          change σ a ≠ σ b
          intro hab'
          by_cases ha : H.connectedComponentMk a = H.connectedComponentMk u₀ <;>
            by_cases hb : H.connectedComponentMk b = H.connectedComponentMk u₀
          · simp only [hσ', ha, hb] at he2
            exact he2 rfl
          · exact hb ((hsame hab hab').symm.trans ha)
          · exact ha ((hsame hab hab').trans hb)
          · simp only [hσ', ha, hb] at he2
            exact he2 hab'
      · have hmem : s(u, w) ∈ T.G.edgeSet ∩ {e | Changed σ e} := ⟨huw, hσuw⟩
        have h2 := (hsub hmem).2
        change σ' u ≠ σ' w at h2
        simp only [hσ', hu, hw] at h2
        exact h2 rfl
    have := charLength_le_of_exists (G := T.G) ⟨σ', hext, le_refl _⟩
    omega
  refine ⟨Function.invFun comp ∘ comp, ⟨φ ∘ comp, ?_⟩, ?_, ?_⟩
  · funext x
    simp only [Function.comp_apply]
    rw [Function.invFun_eq (f := comp) ⟨x, rfl⟩]
    exact congrFun hχ x
  · rw [charLength_invFun_comp]
    exact le_antisymm hle hge
  · rw [ncard_range_invFun_comp, hsurj.range_eq, Set.ncard_univ, card_connectedComponent_unchanged,
      hσl]

/-- **On unrooted binary trees, characters convex on the tree with the smaller score suffice.**
Let $T_1$ and $T_2$ be unrooted binary phylogenetic trees on a finite set of taxa $X$, and let
$\chi : X \to C$ be a character with $l_\chi(T_2) \le l_\chi(T_1)$, where $l_\chi(T)$ is the
parsimony score of $\chi$ on $T$. Then some character $\hat\chi : X \to X$ takes at least as many
states as $\chi$, is convex on $T_2$ (its score there is one less than its number of states), and
has $|l_\chi(T_1) - l_\chi(T_2)| \le |l_{\hat\chi}(T_1) - l_{\hat\chi}(T_2)|$.

Source: the ATLAS roadmap page *The maximum parsimony distance is a metric bounded by the SPR
distance* (item 2), which states it for characters convex on neither tree, on rooted or unrooted
phylogenetic trees that need not be binary. The proof is derived here, following the
construction in the proof of Theorem 3.6 of M. Fischer and S. Kelk, *On the Maximum Parsimony
distance between phylogenetic trees*, arXiv:1402.1553v1, 2014, whose first sentence is stated
there for characters convex on neither tree, on phylogenetic trees that need not be binary, and
without the hypothesis $l_\chi(T_2) \le l_\chi(T_1)$. -/
theorem exists_isConvex_dist_le (T₁ T₂ : UnrootedBinaryTree X) (χ : X → S)
    (h : ℓ[T₂] χ ≤ ℓ[T₁] χ) :
    ∃ χ' : X → X, (Set.range χ).ncard ≤ (Set.range χ').ncard ∧ IsConvex T₂ χ' ∧
      Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ) ≤ Nat.dist (ℓ[T₁] χ') (ℓ[T₂] χ') := by
  have := finite_of_unrootedBinaryTree T₁
  obtain ⟨f, ⟨φ, hφ⟩, hf, hfr⟩ := exists_convex_refinement T₂ χ
  have h1 : ℓ[T₁] χ ≤ ℓ[T₁] f := by
    rw [hφ]
    exact charLength_comp_le T₁ φ f
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hφ, Set.range_comp]
    exact Set.ncard_image_le (Set.toFinite _)
  · rw [IsConvex, hfr, hf]
  · rw [hf, Nat.dist_eq_sub_of_le_right h, Nat.dist_eq_sub_of_le_right (h.trans h1)]
    omega

/-! ### The maximum parsimony distance -/

section Distance

variable [Fintype X] [DecidableEq X]

/-- **The maximum parsimony distance between unrooted binary trees.** For unrooted binary
phylogenetic trees $T_1$ and $T_2$ on a finite set of taxa $X$, $d_{MP}(T_1, T_2)$ is the largest
value of $|l_\chi(T_1) - l_\chi(T_2)|$ over all characters $\chi : X \to X$ (the states of a
character are named by taxa). Here $l_\chi(T)$, the parsimony score of $\chi$ on $T$, is the least
number of edges of $T$ whose two ends get different states, over all assignments of states to the
vertices of $T$ that give each leaf the state of its taxon.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Definition 3.1, which takes the maximum over characters with any finite set
of states, on rooted or unrooted phylogenetic trees that need not be binary. -/
noncomputable def mpDist (T₁ T₂ : UnrootedBinaryTree X) : ℕ :=
  Finset.univ.sup fun χ : X → X => Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ)

-- The defining equation of `mpDist`.
theorem mpDist_def (T₁ T₂ : UnrootedBinaryTree X) :
    mpDist T₁ T₂ = Finset.univ.sup fun χ : X → X => Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ) := by
  rw [mpDist]

theorem dist_charLength_le_mpDist (T₁ T₂ : UnrootedBinaryTree X) (χ : X → S) :
    Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ) ≤ mpDist T₁ T₂ := by
  have := nonempty_of_unrootedBinaryTree T₁
  rw [← charLength_invFun_comp T₁ χ, ← charLength_invFun_comp T₂ χ]
  exact Finset.le_sup (f := fun χ : X → X => Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ)) (Finset.mem_univ _)

/-- **The maximum parsimony distance is attained.** For unrooted binary phylogenetic trees $T_1$
and $T_2$ on a finite set of taxa $X$, some character $\chi : X \to X$ has
$|l_\chi(T_1) - l_\chi(T_2)| = d_{MP}(T_1, T_2)$, where $l_\chi(T)$ is the parsimony score of
$\chi$ on $T$ and $d_{MP}(T_1, T_2)$ is the largest value of $|l_\psi(T_1) - l_\psi(T_2)|$ over
characters $\psi : X \to X$. A corollary of `Finset.exists_mem_eq_sup`.

Source: derived here. -/
theorem exists_dist_charLength_eq_mpDist (T₁ T₂ : UnrootedBinaryTree X) :
    ∃ χ : X → X, Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ) = mpDist T₁ T₂ := by
  obtain ⟨χ, -, hχ⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨id, Finset.mem_univ _⟩
    fun χ : X → X => Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ)
  exact ⟨χ, hχ.symm⟩

/-- **The maximum parsimony distance is a maximum over all characters.** For unrooted binary
phylogenetic trees $T_1$ and $T_2$ on a finite set of taxa $X$, $d_{MP}(T_1, T_2)$ is the
greatest value of $|l_\chi(T_1) - l_\chi(T_2)|$ over all characters $\chi : X \to C$ with any
set of states $C$; here $l_\chi(T)$ is the parsimony score of $\chi$ on $T$.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Definition 3.1, which defines $d_{MP}$ on rooted or unrooted
phylogenetic trees that need not be binary. -/
theorem isGreatest_mpDist (T₁ T₂ : UnrootedBinaryTree X) :
    IsGreatest {d | ∃ (C : Type) (χ : X → C), Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ) = d}
      (mpDist T₁ T₂) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨χ, hχ⟩ := exists_dist_charLength_eq_mpDist T₁ T₂
    exact ⟨X, χ, hχ⟩
  · rintro _ ⟨C, χ, rfl⟩
    exact dist_charLength_le_mpDist T₁ T₂ χ

theorem mpDist_self (T : UnrootedBinaryTree X) : mpDist T T = 0 := by
  simp [mpDist, Nat.dist_self]

theorem mpDist_comm (T₁ T₂ : UnrootedBinaryTree X) : mpDist T₁ T₂ = mpDist T₂ T₁ := by
  simp only [mpDist, Nat.dist_comm]

theorem mpDist_triangle (T₁ T₂ T₃ : UnrootedBinaryTree X) :
    mpDist T₁ T₃ ≤ mpDist T₁ T₂ + mpDist T₂ T₃ :=
  Finset.sup_le fun χ _ => (Nat.dist.triangle_inequality _ (ℓ[T₂] χ) _).trans
    (add_le_add (dist_charLength_le_mpDist T₁ T₂ χ) (dist_charLength_le_mpDist T₂ T₃ χ))

/-- If a cluster of one tree, seen from a leaf, is not a cluster of another tree seen from the
same leaf, the two trees are at maximum parsimony distance at least one. -/
private theorem one_le_mpDist_of_mem_clusterSet {U U' : UnrootedBinaryTree X} {a : X}
    {C : Finset X} (hC : C ∈ clusterSet U a) (hC' : C ∉ clusterSet U' a) : 1 ≤ mpDist U U' := by
  have haC : a ∉ C := notMem_of_mem_clusterSet U a hC
  have hCU : C ∈ edgeSplits U := mem_edgeSplits_of_mem_clusterSet hC
  have hCU' : C ∉ edgeSplits U' := by
    rw [← splitSet_eq_edgeSplits U' a]
    intro hmem
    rcases Finset.mem_union.mp hmem with h' | h'
    · exact hC' h'
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h'
      exact haC (by simpa using notMem_of_mem_clusterSet U' a hD)
  obtain ⟨c, hc⟩ := ((isBinaryHierarchy_clusterSet U a).2.1 C hC).1
  have h1 := charLength_split_le_one U hCU
  have h2 : 2 ≤ ℓ[U'] (fun x => decide (x ∈ C)) := by
    by_contra hlt
    apply hCU'
    have := mem_edgeSplits_of_charLength_le_one U' (fun x => decide (x ∈ C)) (by omega)
      (x := c) (y := a) (by simp [hc, haC])
    simpa [charSplit] using this
  calc 1 ≤ Nat.dist (ℓ[U] (fun x => decide (x ∈ C))) (ℓ[U'] (fun x => decide (x ∈ C))) := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
    _ ≤ mpDist U U' := dist_charLength_le_mpDist U U' _

theorem mpDist_eq_zero_iff (T₁ T₂ : UnrootedBinaryTree X) : mpDist T₁ T₂ = 0 ↔ T₁.Iso T₂ := by
  constructor
  · intro h
    by_contra hiso
    obtain ⟨a⟩ := nonempty_of_unrootedBinaryTree T₁
    have hne : clusterSet T₁ a ≠ clusterSet T₂ a := fun heq => hiso (iso_of_clusterSet_eq a heq)
    obtain ⟨C, hC⟩ := not_forall.mp (mt Finset.ext hne)
    by_cases h1 : C ∈ clusterSet T₁ a
    · have := one_le_mpDist_of_mem_clusterSet h1 (fun h2 => hC (iff_of_true h1 h2))
      omega
    · have h2 : C ∈ clusterSet T₂ a := by
        by_contra h2
        exact hC (iff_of_false h1 h2)
      have := one_le_mpDist_of_mem_clusterSet h2 h1
      rw [mpDist_comm] at this
      omega
  · intro h
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun χ _ => ?_)
    rw [charLength_eq_of_iso h χ, Nat.dist_self]

/-- **The maximum parsimony distance is a metric on unrooted binary trees.** For unrooted binary
phylogenetic trees $T_1$, $T_2$, $T_3$ on a finite set of taxa $X$, the maximum parsimony
distance $d_{MP}$ takes nonnegative integer values and satisfies: $d_{MP}(T_1, T_2) = 0$ exactly
when $T_1$ and $T_2$ are isomorphic (some graph isomorphism maps the leaf of each taxon to the
leaf of the same taxon); $d_{MP}(T_1, T_2) = d_{MP}(T_2, T_1)$; and
$d_{MP}(T_1, T_3) \le d_{MP}(T_1, T_2) + d_{MP}(T_2, T_3)$. Here $d_{MP}(T, T')$ is the largest
value of $|l_\chi(T) - l_\chi(T')|$ over all characters $\chi$ on $X$, where the parsimony score
$l_\chi(T)$ is the least number of edges of $T$ whose two ends get different states, over all
assignments of states to the vertices of $T$ that give each leaf the state of its taxon.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Theorem 3.2, which is stated there for rooted or unrooted phylogenetic
trees, not necessarily binary. -/
theorem mpDist_metric (T₁ T₂ T₃ : UnrootedBinaryTree X) :
    (mpDist T₁ T₂ = 0 ↔ T₁.Iso T₂) ∧ mpDist T₁ T₂ = mpDist T₂ T₁ ∧
      mpDist T₁ T₃ ≤ mpDist T₁ T₂ + mpDist T₂ T₃ :=
  ⟨mpDist_eq_zero_iff T₁ T₂, mpDist_comm T₁ T₂, mpDist_triangle T₁ T₂ T₃⟩


/-- **On unrooted binary trees, the maximum parsimony distance is attained by a convex character.**
For unrooted binary phylogenetic trees $T_1$ and $T_2$ on a finite set of taxa $X$, some character
$\chi : X \to X$ that is convex on $T_1$ or on $T_2$ (its score on that tree is one less than the
number of states it takes) has $|l_\chi(T_1) - l_\chi(T_2)| = d_{MP}(T_1, T_2)$. Here $l_\chi(T)$ is
the parsimony score of $\chi$ on $T$, and the maximum parsimony distance $d_{MP}(T_1, T_2)$ is the
largest value of $|l_\psi(T_1) - l_\psi(T_2)|$ over all characters $\psi$ on $X$.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Theorem 3.6, which is stated there for phylogenetic trees that need not be
binary. -/
theorem exists_isConvex_dist_eq_mpDist (T₁ T₂ : UnrootedBinaryTree X) :
    ∃ χ : X → X, (IsConvex T₁ χ ∨ IsConvex T₂ χ) ∧
      Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ) = mpDist T₁ T₂ := by
  obtain ⟨χ, hχ⟩ := exists_dist_charLength_eq_mpDist T₁ T₂
  rcases le_total (ℓ[T₂] χ) (ℓ[T₁] χ) with h | h
  · obtain ⟨χ', -, hc, hd⟩ := exists_isConvex_dist_le T₁ T₂ χ h
    exact ⟨χ', Or.inr hc, le_antisymm (dist_charLength_le_mpDist T₁ T₂ χ') (hχ ▸ hd)⟩
  · obtain ⟨χ', -, hc, hd⟩ := exists_isConvex_dist_le T₂ T₁ χ h
    refine ⟨χ', Or.inl hc, le_antisymm (dist_charLength_le_mpDist T₁ T₂ χ') ?_⟩
    rw [← hχ, Nat.dist_comm, Nat.dist_comm (ℓ[T₁] χ')]
    exact hd

/-! ### The diameter bound -/

omit [DecidableEq X] in
/-- For every state `c`, a character scores at most the number of taxa whose state is not `c`. -/
private theorem charLength_le_card_filter_ne [DecidableEq S] (T : UnrootedBinaryTree X) (χ : X → S)
    (c : S) :
    ℓ[T] χ ≤ (Finset.univ.filter fun x => χ x ≠ c).card := by
  classical
  set σ : T.V → S := fun v => if h : T.G.degree v = 1 then χ (T.label.symm ⟨v, h⟩) else c
    with hσ
  have hext : IsExtension (fun x => (T.label x).1) χ σ := fun x => by simp [σ, (T.label x).2]
  refine charLength_le_of_exists ⟨σ, hext, ?_⟩
  rw [changeNumber_eq_ncard]
  set bad := Finset.univ.filter fun x => χ x ≠ c with hbad
  -- a vertex whose state is not `c` is the leaf of a taxon in `bad`
  have hleaf : ∀ v, σ v ≠ c → ∃ x ∈ bad, (T.label x).1 = v := by
    intro v hv
    by_cases hd : T.G.degree v = 1
    · refine ⟨T.label.symm ⟨v, hd⟩, ?_, by simp⟩
      simp only [hbad, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hσ, hd] using hv
    · simp [hσ, hd] at hv
  calc (T.G.edgeSet ∩ {e | Changed σ e}).ncard
      ≤ ((bad.biUnion fun x => T.G.incidenceFinset (T.label x).1 : Finset (Sym2 T.V)) :
          Set (Sym2 T.V)).ncard := by
        refine Set.ncard_le_ncard fun e he => ?_
        obtain ⟨he1, he2⟩ := he
        induction e using Sym2.ind with
        | mk a b =>
          change σ a ≠ σ b at he2
          have hab : T.G.Adj a b := he1
          rw [Finset.coe_biUnion]
          simp only [Set.mem_iUnion, Finset.mem_coe, SimpleGraph.coe_incidenceFinset]
          by_cases ha : σ a = c
          · obtain ⟨x, hx, hxv⟩ := hleaf b (ha ▸ he2.symm)
            exact ⟨x, hx, (SimpleGraph.mk'_mem_incidenceSet_iff _).mpr ⟨hab, Or.inr hxv⟩⟩
          · obtain ⟨x, hx, hxv⟩ := hleaf a ha
            exact ⟨x, hx, (SimpleGraph.mk'_mem_incidenceSet_iff _).mpr ⟨hab, Or.inl hxv⟩⟩
    _ = (bad.biUnion fun x => T.G.incidenceFinset (T.label x).1).card := Set.ncard_coe_finset _
    _ ≤ ∑ x ∈ bad, (T.G.incidenceFinset (T.label x).1).card := Finset.card_biUnion_le
    _ = ∑ x ∈ bad, 1 := Finset.sum_congr rfl fun x _ => by
        rw [SimpleGraph.card_incidenceFinset_eq_degree, (T.label x).2]
    _ = bad.card := by simp

/-- **Diameter bound for the maximum parsimony distance on unrooted binary trees.** For unrooted
binary phylogenetic trees $T_1$ and $T_2$ on a set of $n$ taxa, the maximum parsimony distance
satisfies $d_{MP}(T_1, T_2) \le n - 2\sqrt n + 1$. Here $d_{MP}(T_1, T_2)$ is the largest value of
$|l_\chi(T_1) - l_\chi(T_2)|$ over all characters $\chi$ on the taxa, where $l_\chi(T)$ is the
parsimony score of $\chi$ on $T$.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Theorem 3.15, which is stated there for phylogenetic trees that need not be
binary. -/
theorem mpDist_le (T₁ T₂ : UnrootedBinaryTree X) :
    (mpDist T₁ T₂ : ℝ) ≤ Fintype.card X - 2 * √(Fintype.card X : ℝ) + 1 := by
  classical
  obtain ⟨χ, hχ⟩ := exists_dist_charLength_eq_mpDist T₁ T₂
  rw [← hχ]
  have := nonempty_of_unrootedBinaryTree T₁
  obtain ⟨c, -, hmax⟩ := Finset.exists_max_image (Finset.univ.image χ)
    (fun s => (Finset.univ.filter fun x => χ x = s).card) (Finset.univ_nonempty.image _)
  set n := Fintype.card X with hn
  set m := (Finset.univ.filter fun x => χ x = c).card with hm
  set r := (Set.range χ).ncard with hr
  have hr' : r = (Finset.univ.image χ).card := by
    rw [hr, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hnm : n ≤ r * m := by
    calc n = ∑ s ∈ Finset.univ.image χ, (Finset.univ.filter fun x => χ x = s).card :=
          Finset.card_eq_sum_card_image χ Finset.univ
      _ ≤ ∑ _s ∈ Finset.univ.image χ, m := Finset.sum_le_sum hmax
      _ = r * m := by rw [Finset.sum_const, smul_eq_mul, hr']
  have hne : (Finset.univ.filter fun x => χ x ≠ c).card + m = n := by
    rw [hm, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hup1 := charLength_le_card_filter_ne T₁ χ c
  have hup2 := charLength_le_card_filter_ne T₂ χ c
  have hlow1 := ncard_range_le_charLength_add_one T₁ χ
  have hlow2 := ncard_range_le_charLength_add_one T₂ χ
  have hd : Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ) + r + m ≤ n + 1 := by
    unfold Nat.dist
    omega
  have hd' : (Nat.dist (ℓ[T₁] χ) (ℓ[T₂] χ) : ℝ) + r + m ≤ n + 1 := by exact_mod_cast hd
  have hnm' : (n : ℝ) ≤ r * m := by exact_mod_cast hnm
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [sq_nonneg ((m : ℝ) - r), sq_nonneg (2 * √(n : ℝ) - m - r)]

end Distance

/-! ### Subtree prune and regraft -/

section SPR

variable [Fintype X] [DecidableEq X]

open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted (RestrictionsAgree)
open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted
  (RootedRestrictionsAgree)

/-- **Unrooted subtree prune and regraft.** For unrooted binary phylogenetic trees $T$ and $T'$
on a finite set of taxa $X$, $T'$ is obtained from $T$ by one unrooted subtree prune and regraft
(SPR) operation when, for some set of taxa $A \subseteq X$: $A$ is a side of an edge of $T$ and a
side of an edge of $T'$; $T$ and $T'$ display the same quartets $xy|zw$ on distinct taxa
$x, y, z, w \notin A$; and for every taxon $d \notin A$ and all distinct $a, b, c \in A$, $T$
displays the quartet $ab|cd$ exactly when $T'$ does. A tree displays the quartet $xy|zw$ when
some side of one of its edges contains $x$ and $y$ but neither $z$ nor $w$.

Either side of an edge may serve as $A$. The rooted SPR operation (`IsRSPRStep`) is a different
notion: it acts on rooted binary trees, each written as an unrooted binary tree with one more
taxon $\rho$ whose leaf hangs from the root, and the side it prunes never contains $\rho$.

Source: introduced here, for the SPR operation of M. Fischer and S. Kelk, *On the Maximum
Parsimony distance between phylogenetic trees*, arXiv:1402.1553v1, 2014, Section 2, which is
defined there by cutting an edge and reattaching the pruned subtree, by the edge that was cut, at
a new vertex placed on an edge of the remaining tree, then suppressing the leftover vertex of
degree two. -/
def IsSPRStep (T T' : UnrootedBinaryTree X) : Prop :=
  ∃ A : Finset X, A ∈ edgeSplits T ∧ A ∈ edgeSplits T' ∧ RestrictionsAgree T T' Aᶜ ∧
    ∀ d ∉ A, RootedRestrictionsAgree d T T' A

-- The defining property of `IsSPRStep`.
theorem isSPRStep_iff (T T' : UnrootedBinaryTree X) :
    IsSPRStep T T' ↔ ∃ A : Finset X, A ∈ edgeSplits T ∧ A ∈ edgeSplits T' ∧
      RestrictionsAgree T T' Aᶜ ∧ ∀ d ∉ A, RootedRestrictionsAgree d T T' A := by
  rw [IsSPRStep]

/-- **The unrooted SPR distance.** For unrooted binary phylogenetic trees $T$ and $T'$ on a finite
set of taxa $X$, $d_{SPR}(T, T')$ is the least natural number $k$ for which some unrooted binary
phylogenetic trees $T = T_0, T_1, \dots, T_k$ on $X$, each obtained from the one before by one
unrooted subtree prune and regraft operation (`IsSPRStep`), end with a tree $T_k$ isomorphic to
$T'$ (some graph isomorphism maps the leaf of each taxon to the leaf of the same taxon); it is $0$
when there is no such $k$.

It counts unrooted SPR operations. The rooted SPR distance (`rsprDist`) is a different notion: it
counts rooted SPR operations between rooted binary trees, each written as an unrooted binary tree
with one more taxon $\rho$ whose leaf hangs from the root.

Source: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic trees*,
arXiv:1402.1553v1, 2014, Section 2, which defines the SPR distance of two unrooted phylogenetic
trees as the least number of SPR operations turning one into the other, and studies it for
binary trees. -/
noncomputable def sprDist (T T' : UnrootedBinaryTree X) : ℕ :=
  sInf {k | ∃ f : Fin (k + 1) → UnrootedBinaryTree X, f 0 = T ∧ (f (Fin.last k)).Iso T' ∧
    ∀ i : Fin k, IsSPRStep (f i.castSucc) (f i.succ)}

-- The defining equation of `sprDist`.
theorem sprDist_def (T T' : UnrootedBinaryTree X) :
    sprDist T T' = sInf {k | ∃ f : Fin (k + 1) → UnrootedBinaryTree X, f 0 = T ∧
      (f (Fin.last k)).Iso T' ∧ ∀ i : Fin k, IsSPRStep (f i.castSucc) (f i.succ)} := by
  rw [sprDist]

end SPR

end Domains.Biology.Phylogenetics.MaximumParsimonyDistance

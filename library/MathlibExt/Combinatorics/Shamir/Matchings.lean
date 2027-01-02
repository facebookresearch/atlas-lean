/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Counting disjoint triple covers and their deletion weights -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Counting perfect matchings after deleting vertices or edges -/

section
open Finset

open Classical in
/-- **Perfect matchings on a specified vertex set.** For a finite family $H$ of finite edges and a
finite ground set $V$, this is the set of subfamilies of $H$ whose edges are pairwise disjoint and
whose union is exactly $V$. No uniform edge size is required.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (abstract and Section 1)][kahn2023shamir]
uses disjoint edges covering the vertices in a uniform hypergraph. The definition here also allows
edges of different sizes. -/
@[expose]
noncomputable def matchings {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α)) :
    Finset (Finset (Finset α)) :=
  H.powerset.filter fun M : Finset (Finset α) =>
    (M : Set (Finset α)).PairwiseDisjoint id ∧ M.biUnion id = V

/-- **Edges outside a deleted vertex set.** For a finite edge family $H$ and finite vertex set
$Z$, the surviving family consists exactly of $e\in H$ with $e\cap Z=\varnothing$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 5, definition of the
weight)][kahn2023shamir]. -/
@[expose] def survivingEdges {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (Z : Finset α) :=
  H.filter (fun e => Disjoint e Z)

/-- **Matching weight of a deletion set.** For a finite ground set $V$, a finite edge family $H$,
and a finite vertex set $Z$, the weight of $Z$ counts the perfect matchings on $V\setminus Z$
using edges of $H$ disjoint from $Z$. The set $Z$ need not be an edge.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 5, definition of the
weight)][kahn2023shamir]. -/
@[expose] noncomputable def matchWeight {α : Type*} [DecidableEq α] (V : Finset α)
    (H : Finset (Finset α)) (Z : Finset α) := (matchings (V \ Z) (survivingEdges H Z)).card

/-- **Characterization of a matching.** A finite edge family $M$ is a perfect matching of $H$ on
$V$ exactly when $M\subseteq H$, its distinct edges are disjoint, and their union is $V$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (abstract and Section 1)][kahn2023shamir]
uses disjoint edges covering the vertices in a uniform hypergraph. The definition here also allows
edges of different sizes. -/
lemma mem_matchings {α : Type*} [DecidableEq α] {V : Finset α} {H M : Finset (Finset α)} :
    M ∈ matchings V H ↔ M ⊆ H ∧ (M : Set (Finset α)).PairwiseDisjoint id ∧ M.biUnion id = V := by
  simp only [matchings, mem_filter, mem_powerset]

/-- **Present-edge weight counts its matchings.** For a nonempty $e\in H$ contained in $V$, the
weight of $e$ is the number of perfect matchings of $H$ on $V$ containing $e$. Removing $e$ from
such a matching gives the bijection.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 5, (59))][kahn2023shamir]. -/
lemma matchWeight_eq_containing {α : Type*} [DecidableEq α] {V e : Finset α} {H : Finset (Finset α)}
    (heH : e ∈ H) (heV : e ⊆ V) (he : e.Nonempty) :
    matchWeight V H e = ((matchings V H).filter (e ∈ ·)).card := by
  classical
  let T := matchings (V \ e) (survivingEdges H e)
  have hdis (M : Finset (Finset α)) (hM : M ∈ T) : ∀ a ∈ M, Disjoint a e :=
    fun a ha => (mem_filter.mp ((mem_matchings.mp hM).1 ha)).2
  have hn (M : Finset (Finset α)) (hM : M ∈ T) : e ∉ M := fun h =>
    he.ne_empty (disjoint_self.mp (hdis M hM e h))
  apply card_bij (fun M (_ : M ∈ T) => insert e M)
  · intro M hM
    obtain ⟨hsub, hpair, hcover⟩ := mem_matchings.mp hM
    apply mem_filter.mpr
    refine ⟨mem_matchings.mpr ⟨insert_subset heH (hsub.trans (filter_subset _ _)), ?_, ?_⟩,
      mem_insert_self ..⟩
    · intro x hx y hy hxy
      change Disjoint x y
      rcases mem_insert.mp hx with hxe | hxM
      · rcases mem_insert.mp hy with hye | hyM
        · exact (hxy (hxe.trans hye.symm)).elim
        · simpa only [hxe, id_eq] using (hdis M hM _ hyM).symm
      · rcases mem_insert.mp hy with hye | hyM
        · simpa only [hye, id_eq] using hdis M hM _ hxM
        · exact hpair hxM hyM hxy
    · rw [biUnion_insert, hcover]
      exact union_sdiff_of_subset heV
  · intro M hM N hN h
    simpa [hn M hM, hn N hN] using congrArg (fun X : Finset (Finset α) => X.erase e) h
  · intro M hM
    obtain ⟨hm, heM⟩ := mem_filter.mp hM
    obtain ⟨hsub, hd, hcover⟩ := mem_matchings.mp hm
    refine ⟨M.erase e, mem_matchings.mpr ⟨?_, hd.subset (by exact erase_subset _ _), ?_⟩,
      insert_erase heM⟩
    · intro a ha
      exact mem_filter.mpr ⟨hsub (mem_of_mem_erase ha),
        hd (mem_of_mem_erase ha) heM (ne_of_mem_erase ha)⟩
    · ext x
      rw [mem_sdiff, ← hcover]
      constructor
      · intro h
        obtain ⟨a, ha, hx⟩ := mem_biUnion.mp h
        exact ⟨mem_biUnion.mpr ⟨a, mem_of_mem_erase ha, hx⟩,
          disjoint_left.mp (hd (mem_of_mem_erase ha) heM (ne_of_mem_erase ha)) hx⟩
      · rintro ⟨h, hx⟩
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨fun heq => hx (heq ▸ hxa), ha⟩, hxa⟩

/-- **Size of a perfect triple matching.** If $|V|=3n$ and every edge of $H$ has size three, every
perfect matching of $H$ on $V$ has exactly $n$ edges. This includes $n=0$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 5, (51), (59))][kahn2023shamir]. -/
lemma size_of_triple_matching {α : Type*} [DecidableEq α] {V : Finset α} {H M : Finset (Finset α)}
    {n : ℕ} (hV : V.card = 3 * n) (hH : ∀ e ∈ H, e.card = 3) (hM : M ∈ matchings V H) :
    M.card = n := by
  obtain ⟨hsub, hd, hcover⟩ := mem_matchings.mp hM
  have h : 3 * n = M.card * 3 := calc
    _ = (M.biUnion id).card := by rw [hcover, hV]
    _ = ∑ e ∈ M, e.card := card_biUnion hd
    _ = ∑ _e ∈ M, 3 := sum_congr rfl fun e he => hH e (hsub he)
    _ = _ := by simp
  omega

/-- **Sum of present-edge weights.** Let $|V|=3n$ and let every edge of $H$ be a triple contained
in $V$. Then $\sum_{e\in H}\Phi(H-e)=n\Phi(H)$, where deletion of $e$ removes its three vertices
and matchings cover the indicated ground sets.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 5, (59))][kahn2023shamir]. -/
lemma sum_matchWeight {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
    {n : ℕ} (hV : V.card = 3 * n) (hH : ∀ e ∈ H, e.card = 3 ∧ e ⊆ V) :
    ∑ e ∈ H, matchWeight V H e = (matchings V H).card * n := by
  classical
  let P := matchings V H
  let R := fun (e : Finset α) (M : Finset (Finset α)) => e ∈ M
  calc
    _ = ∑ e ∈ H, (P.bipartiteAbove R e).card := by
      apply sum_congr rfl
      intro e he
      exact matchWeight_eq_containing he (hH e he).2 (card_pos.mp (by rw [(hH e he).1]; decide))
    _ = ∑ M ∈ P, (H.bipartiteBelow R M).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = ∑ M ∈ P, n := by
      apply sum_congr rfl
      intro M hM
      have he : H.bipartiteBelow R M = M := by
        ext e
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_matchings.mp hM).1 h, h⟩⟩
      rw [he]
      exact size_of_triple_matching hV (fun e he => (hH e he).1) hM
    _ = _ := by simp [P]

end

/-! ## Decomposition by the edge covering one vertex -/

section
open Finset

/-- **Matching count from one vertex star.** For $x\in V$ and a finite family $H$ of edges
contained in $V$, the matching count on $V$ is the sum of the matching weights of the edges
containing $x$. Each matching uses exactly one such edge.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 7, (70))][kahn2023shamir]. -/
lemma cover_once {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
    (hH : ∀ e ∈ H, e ⊆ V) (x : α) (hx : x ∈ V) :
    (matchings V H).card = ∑ e ∈ H.filter (x ∈ ·), matchWeight V H e := by
  let T := H.filter (x ∈ ·)
  let P := matchings V H
  let R := fun (e : Finset α) (M : Finset (Finset α)) => e ∈ M
  have hcount (M : Finset (Finset α)) (hM : M ∈ P) : (T.bipartiteBelow R M).card = 1 := by
    obtain ⟨hsub, hd, hc⟩ := mem_matchings.mp hM
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp (hc ▸ hx : x ∈ M.biUnion id)
    apply card_eq_one.mpr
    refine ⟨a, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hsub ha, hxa⟩, ha⟩
    · intro b hb
      obtain ⟨ht, hbm⟩ := mem_filter.mp hb
      by_contra hne
      exact disjoint_left.mp (hd hbm ha hne) (mem_filter.mp ht).2 hxa
  calc
    _ = ∑ M ∈ P, (T.bipartiteBelow R M).card := by simp [sum_congr rfl hcount, P]
    _ = ∑ e ∈ T, (P.bipartiteAbove R e).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R).symm
    _ = _ := by
      apply sum_congr rfl
      intro e he
      obtain ⟨heH, hxe⟩ := mem_filter.mp he
      exact (matchWeight_eq_containing heH (hH e heH) ⟨x, hxe⟩).symm

/-- **Weight after a one-vertex replacement.** Let every edge of $H$ lie in $V$, and take $x\in
V$, $x\ne y$, $x\notin Y$. To compute the weight of $Y\cup\{y\}$, sum over present edges $e$
containing $x$ and disjoint from $Y$. The summand is zero if $y\in e$; otherwise it is the weight
of $(e\setminus\{x\})\cup\{y\}$ in the system obtained by deleting $Y\cup\{x\}$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 7, (70))][kahn2023shamir]. -/
lemma swap_weight_sum {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
    (hH : ∀ e ∈ H, e ⊆ V) (Y : Finset α) {x y : α} (hxV : x ∈ V) (hxy : x ≠ y) (hx : x ∉ Y) :
    matchWeight V H (insert y Y) =
      ∑ e ∈ H.filter (fun e => x ∈ e ∧ Disjoint e Y), if y ∈ e then 0 else
        matchWeight (V \ insert x Y) (survivingEdges H (insert x Y)) (insert y (e.erase x)) := by
  classical
  let U := V \ insert y Y
  let B := survivingEdges H (insert y Y)
  have hxU : x ∈ U := mem_sdiff.mpr ⟨hxV, by simp [hxy, hx]⟩
  have hB (e : Finset α) (he : e ∈ B) : e ⊆ U := by
    obtain ⟨hem, hd⟩ := mem_filter.mp he
    exact fun v hv => mem_sdiff.mpr ⟨hH e hem hv, disjoint_left.mp hd hv⟩
  have hrepl (e : Finset α) (hxe : x ∈ e) : insert y Y ∪ e = insert x Y ∪ insert y (e.erase x) := by
    ext v
    simp only [mem_union, mem_insert, mem_erase]
    by_cases h : v = x
    · subst v; simp [hxe]
    · tauto
  have heq (e : Finset α) (hex : x ∈ e) : matchWeight U B e =
      matchWeight (V \ insert x Y) (survivingEdges H (insert x Y)) (insert y (e.erase x)) := by
    have hv : U \ e = (V \ insert x Y) \ insert y (e.erase x) := by
      simp only [U, sdiff_sdiff, hrepl e hex]
    have hh : survivingEdges B e = survivingEdges (survivingEdges H (insert x Y))
        (insert y (e.erase x)) := by
      ext a
      simp only [B, survivingEdges, mem_filter, and_assoc, ← disjoint_union_right, hrepl e hex]
    simp only [matchWeight, hv, hh]
  change (matchings U B).card = _
  rw [cover_once U B hB x hxU]
  simp only [B, survivingEdges, filter_filter, sum_filter]
  apply sum_congr rfl
  intro e he
  by_cases hxe : x ∈ e <;> by_cases hye : y ∈ e <;> by_cases hd : Disjoint e Y <;>
    simp only [hxe, hye, hd, disjoint_insert_right, not_true_eq_false, not_false_eq_true,
      and_true, and_false, ↓reduceIte]
  simpa only [B, survivingEdges, disjoint_insert_right] using heq e hxe

end

/-! ## Concentration of the actual deletion weight on a non-heavy sample -/

section
open Finset

/-- **Residual matchings surviving edge deletions.** Deleting edges $T$ from $H$ and then deleting
vertices $Z$ leaves precisely the perfect matchings of the residual system on $V\setminus Z$ that
use no edge of $T$. Neither $T\subseteq H$ nor uniform edge size is required.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (96)–(97),
(104))][kahn2023shamir]. -/
lemma family_after_deletions {α : Type*} [DecidableEq α] (V Z : Finset α)
    (H T : Finset (Finset α)) :
    matchings (V \ Z) (survivingEdges (H \ T) Z) =
      (matchings (V \ Z) (survivingEdges H Z)).filter (fun M => Disjoint M T) := by
  ext M
  simp only [mem_filter, mem_matchings]
  constructor
  · rintro ⟨h, hd, hV⟩
    have h₁ : M ⊆ survivingEdges H Z := fun e he => mem_filter.mpr
      ⟨(mem_sdiff.mp (mem_filter.mp (h he)).1).1, (mem_filter.mp (h he)).2⟩
    exact ⟨⟨h₁, hd, hV⟩, disjoint_left.mpr fun e he => (mem_sdiff.mp (mem_filter.mp (h he)).1).2⟩
  · rintro ⟨⟨h, hd, hV⟩, hdis⟩
    exact ⟨fun e he => mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (h he)).1,
      disjoint_left.mp hdis he⟩, (mem_filter.mp (h he)).2⟩, hd, hV⟩

end

end MathlibExt.Combinatorics.Shamir

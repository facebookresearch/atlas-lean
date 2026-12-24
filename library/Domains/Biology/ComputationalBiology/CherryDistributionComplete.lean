/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Domains.Biology.ComputationalBiology.CherryDistribution
import all MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
import all Domains.Biology.ComputationalBiology.CherryDistribution
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate

/-!
# Distribution, variance, and normal limit of cherries in unrooted binary trees

This file proves the three remaining theorems from McKenzie and Steel (2000), Section 4.2:

1. `uniformProb_cherryCount_eq` (Theorem 4(a), Hendy and Penny 1982): exact PMF of the cherry
   count $C_n$ under the uniform model on $n \ge 4$ taxa.
2. `cherryVariance_eq` (Theorem 4(b), Steel 1988): exact variance
   $\mathrm{Var}[C_n] = n(n-1)(n-4)(n-5) / (2(2n-5)^2(2n-7))$.
3. `tendsto_uniformProb_normalized_cherryCount` (Corollary 5): convergence in distribution of
   $(C_n - n/4)/\sqrt{n/16}$ to $\mathcal{N}(0, 1)$.

We establish the leaf-insertion recurrence
$N(n+1, k) = (n - 3 + 2k)\,N(n, k) + (n - 2k + 2)\,N(n, k - 1)$
directly on `IsBinaryHierarchy`, deduce Theorems 4(a) and 4(b) by induction, and prove
Corollary 5 via Stirling's formula, Riemann-sum convergence, and Chebyshev's inequality.

## References

* [A. McKenzie and M. Steel, *Distributions of cherries for two models of trees* (§4.2, Theorem 4
  and Corollary 5, pp. 86–88)][mckenzie2000distributions] (with the earlier results of Hendy and
  Penny 1982 and Steel 1988 discussed under Theorem 4 on p. 86).
-/

@[expose] public section

open private Beyond cluster_mem cluster_injective two_children cluster_nonempty cluster_child_ne
  exists_child_toward no_child_of_leaf degree_label label_ne_root adj_unique_of_degree_one
  cluster_label cluster_mono cluster_root exists_root_nbr ancestor_unique
  from MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount

open private cherryCount_eq_of_iso cherryCount_le classCherryCount classCherryCount_le
  classesWith_eq finite_treeClass cherry_iff_cluster cherryAt cherryAt_iso pairInClass
  cherryCount_eq_sum classCherryCount_eq_sum
  from Domains.Biology.ComputationalBiology.CherryDistribution

namespace WantedExt.Biology.ComputationalBiology.CherryDistributionWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Filter Topology ProbabilityTheory Finset
open scoped Nat

/-- The variance of the cherry count under the uniform model on `n` taxa. -/
noncomputable def cherryVariance (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n.choose 2 + 1), ((k : ℝ) - cherryMean n) ^ 2 * uniformProb n (· = k)

namespace CherryDistributionComplete

/-! ### Part 1: Cherry count on binary hierarchies and leaf-insertion recurrence -/

/-- A binary hierarchy on a finite set `S` has `2 * |S| - 1` clusters when `S` is nonempty. -/
private theorem card_binaryHierarchy {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) (hS : S.Nonempty) :
    H.card = 2 * S.card - 1 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S H with
  | _ m ih =>
    by_cases hm1 : m = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hn.trans hm1)
      have hHeq : H = {{a}} := by
        ext C
        simp only [mem_singleton]
        constructor
        · intro hC
          obtain ⟨hne, hsub⟩ := hH.2.1 C hC
          exact Finset.Subset.antisymm hsub (by
            obtain ⟨x, hx⟩ := hne
            have := Finset.mem_singleton.mp (hsub hx)
            subst this
            exact Finset.singleton_subset_iff.mpr hx)
        · rintro rfl; exact hH.1
      rw [hHeq]; simp [hm1]
    · have hmgt : 1 < S.card := by have := hS.card_pos; omega
      obtain ⟨D₁, hD₁, D₂, hD₂, hdisj, hunion⟩ := hH.2.2.2.2 S hH.1 hmgt
      have hne1 : D₁.Nonempty := (hH.2.1 D₁ hD₁).1
      have hne2 : D₂.Nonempty := (hH.2.1 D₂ hD₂).1
      have hcard_add : D₁.card + D₂.card = S.card := by
        rw [← card_union_of_disjoint hdisj, hunion]
      have hlt1 : D₁.card < m := by have := hne2.card_pos; omega
      have hlt2 : D₂.card < m := by have := hne1.card_pos; omega
      let H₁ := H.filter (· ⊆ D₁)
      let H₂ := H.filter (· ⊆ D₂)
      have hH₁ : IsBinaryHierarchy D₁ H₁ := isBinaryHierarchy_filter hH hD₁
      have hH₂ : IsBinaryHierarchy D₂ H₂ := isBinaryHierarchy_filter hH hD₂
      have hsplit : H = insert S (H₁ ∪ H₂) := by
        ext C
        simp only [mem_insert, mem_union, H₁, H₂, mem_filter]
        constructor
        · intro hC
          by_cases hCS : C = S
          · exact Or.inl hCS
          · right
            rcases hH.2.2.2.1 C hC D₁ hD₁ with h1 | h1 | h1
            · exact Or.inl ⟨hC, h1⟩
            · rcases hH.2.2.2.1 C hC D₂ hD₂ with h2 | h2 | h2
              · exact Or.inr ⟨hC, h2⟩
              · exfalso; apply hCS
                exact Finset.Subset.antisymm (hH.2.1 C hC).2
                  (hunion ▸ Finset.union_subset h1 h2)
              · have hsub1 : C ⊆ D₁ := by
                  intro x hx
                  have hxS := (hH.2.1 C hC).2 hx
                  rw [← hunion, mem_union] at hxS
                  exact hxS.resolve_right (Finset.disjoint_left.mp h2 hx)
                exact Or.inl ⟨hC, hsub1⟩
            · right
              refine ⟨hC, fun x hx => ?_⟩
              have hxS := (hH.2.1 C hC).2 hx
              rw [← hunion, mem_union] at hxS
              exact hxS.resolve_left (Finset.disjoint_left.mp h1 hx)
        · rintro (rfl | ⟨hC, _⟩ | ⟨hC, _⟩)
          · exact hH.1
          · exact hC
          · exact hC
      have hS_not : S ∉ H₁ ∪ H₂ := by
        simp only [mem_union, H₁, H₂, mem_filter, not_or, not_and]
        refine ⟨fun _ h => ?_, fun _ h => ?_⟩
        · have := card_le_card h; omega
        · have := card_le_card h; omega
      have hdisj12 : Disjoint H₁ H₂ := by
        rw [Finset.disjoint_left]
        intro C h1 h2
        obtain ⟨hC, hs1⟩ := mem_filter.mp h1
        obtain ⟨_, hs2⟩ := mem_filter.mp h2
        obtain ⟨x, hx⟩ := (hH.2.1 C hC).1
        exact Finset.disjoint_left.mp hdisj (hs1 hx) (hs2 hx)
      rw [hsplit, card_insert_of_notMem hS_not, card_union_of_disjoint hdisj12,
        ih D₁.card hlt1 hH₁ hne1 rfl, ih D₂.card hlt2 hH₂ hne2 rfl]
      have := hne1.card_pos; have := hne2.card_pos; omega

/-- Two distinct clusters of size `2` in a binary hierarchy are disjoint. -/
private theorem disjoint_of_card_two {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) {C D : Finset α}
    (hC : C ∈ H) (hD : D ∈ H) (hC2 : C.card = 2) (hD2 : D.card = 2) (hne : C ≠ D) :
    Disjoint C D := by
  rcases hH.2.2.2.1 C hC D hD with h | h | h
  · exact False.elim (hne (Finset.eq_of_subset_of_card_le h (by omega)))
  · exact False.elim (hne (Finset.eq_of_subset_of_card_le h (by omega)).symm)
  · exact h

/-- In a binary hierarchy on `S` with `|S| ≥ 3`, at most one cluster has size `|S| - 1`. -/
private theorem eq_of_card_pred {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) (hS : 3 ≤ S.card)
    {C D : Finset α} (hC : C ∈ H) (hD : D ∈ H)
    (hCc : C.card = S.card - 1) (hDc : D.card = S.card - 1) : C = D := by
  rcases hH.2.2.2.1 C hC D hD with h | h | h
  · exact Finset.eq_of_subset_of_card_le h (by omega)
  · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
  · exfalso
    have hsub : C ∪ D ⊆ S := Finset.union_subset (hH.2.1 C hC).2 (hH.2.1 D hD).2
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint h] at hcard
    omega

/-- In a binary hierarchy on `S` with `|S| ≥ 3`, if `S.erase b ∈ H`, then no cluster of size 2
contains `b`. -/
private theorem not_mem_card_two_of_erase_mem {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) (hS : 3 ≤ S.card)
    {b : α} (hb : b ∈ S) (her : S.erase b ∈ H) {C : Finset α} (hC : C ∈ H) (hC2 : C.card = 2) :
    b ∉ C := by
  intro hbC
  rcases hH.2.2.2.1 C hC (S.erase b) her with h | h | h
  · exact (mem_erase.mp (h hbC)).1 rfl
  · have := card_le_card h
    rw [card_erase_of_mem hb] at this
    by_cases hS3 : S.card = 3
    · have : S.erase b = C := Finset.eq_of_subset_of_card_le h (by rw [card_erase_of_mem hb]; omega)
      exact (mem_erase.mp (this.symm ▸ hbC)).1 rfl
    · omega
  · have hsub : C ⊆ {b} := by
      intro x hx
      have hxS := (hH.2.1 C hC).2 hx
      by_contra hxb
      exact Finset.disjoint_left.mp h hx (mem_erase.mpr ⟨by simpa using hxb, hxS⟩)
    have := card_le_card hsub
    simp at this; omega

/-- A cluster of size `|S| - 1` in `H` is of the form `S.erase b` for a unique `b ∈ S`. -/
private theorem exists_erase_of_card_pred {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) {C : Finset α} (hC : C ∈ H)
    (hCc : C.card = S.card - 1) (hS : 1 ≤ S.card) :
    ∃ b ∈ S, C = S.erase b := by
  have hsub := (hH.2.1 C hC).2
  have hsdiff : (S \ C).card = 1 := by
    rw [card_sdiff_of_subset hsub]; omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsdiff
  have hbS : b ∈ S := (Finset.mem_sdiff.mp (hb ▸ mem_singleton_self b)).1
  refine ⟨b, hbS, ?_⟩
  ext x
  simp only [mem_erase]
  constructor
  · intro hx
    refine ⟨?_, hsub hx⟩
    intro hxb
    rw [hxb] at hx
    exact (Finset.mem_sdiff.mp (hb ▸ mem_singleton_self b)).2 hx
  · rintro ⟨hxb, hxS⟩
    by_contra hxC
    have : x ∈ S \ C := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
    rw [hb, mem_singleton] at this
    exact hxb this

/-- Cherry count of a binary hierarchy `H` on `S` (corresponding to a tree on `|S| + 1` leaves
rooted at an extra leaf `a ∉ S`). -/
private def hierCherryCount {α : Type*} (S : Finset α)
    (H : Finset (Finset α)) : ℕ :=
  (H.filter (fun C => C.card = 2)).card + (H.filter (fun C => C.card = S.card - 1)).card

/-- Root-cherry characterization: `{a, b}` is a cherry of `T` iff `(univ.erase a).erase b` is a
cluster of `T` rooted at `a` (for `n ≥ 4`). -/
private theorem cherry_root_iff_erase {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a b : X) (hba : b ≠ a) (hn : 4 ≤ Fintype.card X) :
    (∃ v : T.V, T.G.Adj (T.label a : T.V) v ∧ T.G.Adj (T.label b : T.V) v) ↔
      (Finset.univ.erase a).erase b ∈ clusterSet T a := by
  classical
  have hS : (Finset.univ.erase a : Finset X).card = Fintype.card X - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ]
  have hH : IsBinaryHierarchy (Finset.univ.erase a) (clusterSet T a) :=
    isBinaryHierarchy_clusterSet T a
  constructor
  · rintro ⟨v, hav, hbv⟩
    have hvs : v ≠ T.label a := hav.ne.symm
    have hdeg3 : T.G.degree v = 3 := T.degree_eq_three v (fun h => by
      obtain ⟨x, hx⟩ := T.label.surjective ⟨v, h⟩
      have hxv : (T.label x : T.V) = v := congrArg Subtype.val hx
      have hxa : x ≠ a := fun he => hvs (by rw [← hxv, he])
      have hxb : x ≠ b := fun he => hbv.ne (by rw [← hxv, he])
      have hd1 : T.G.degree v = 1 := by rw [← hxv]; exact degree_label T x
      have := adj_unique_of_degree_one hd1 hav.symm hbv.symm
      exact hba (T.label.injective (Subtype.ext this.symm)))
    obtain ⟨l, r, hlr, hl, hr, hdl, hdr, hall⟩ := two_children T.isTree hdeg3 hvs
    have hdv1 : T.G.dist (T.label a) v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hav
    have hdb : T.G.dist (T.label a) (T.label b) = 2 := by
      have hle : T.G.dist (T.label a) (T.label b) ≤ 2 := by
        calc T.G.dist (T.label a) (T.label b)
            ≤ T.G.dist (T.label a) v + T.G.dist v (T.label b) := T.isTree.1.dist_triangle
          _ = 1 + 1 := by rw [hdv1, SimpleGraph.dist_eq_one_iff_adj.mpr hbv.symm]
          _ = 2 := rfl
      have hne0 : T.G.dist (T.label a) (T.label b) ≠ 0 := by
        intro h0
        have := (T.G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (fun hn => hn (T.isTree.1 _ _))
        exact hba (T.label.injective (Subtype.ext this.symm))
      have hne1 : T.G.dist (T.label a) (T.label b) ≠ 1 := by
        intro h1
        have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h1
        have := adj_unique_of_degree_one (degree_label T a) hav hadj
        exact hbv.ne this.symm
      omega
    have hb_lr : (T.label b : T.V) = l ∨ (T.label b : T.V) = r :=
      hall (T.label b) hbv.symm (by omega)
    have hstep_child : ∀ x : X, x ≠ a → x ≠ b →
        ∃ u : T.V, (u = l ∨ u = r) ∧ Beyond T.G (T.label a) u (T.label x) := by
      intro x hxa hxb
      have hxne : (T.label a : T.V) ≠ T.label x := (label_ne_root T hxa).symm
      obtain ⟨u0, hau0, _, hbu0⟩ := exists_child_toward T.isTree.1
        (by simp [Beyond] : Beyond T.G (T.label a) (T.label a) (T.label x)) hxne
      have hu0v : u0 = v := adj_unique_of_degree_one (degree_label T a) hau0 hav
      subst u0
      have hxne_v : v ≠ T.label x := fun h => by
        have := degree_label T x; rw [← h, hdeg3] at this; omega
      obtain ⟨u, hvu, hdu, hbu⟩ := exists_child_toward T.isTree.1 hbu0 hxne_v
      exact ⟨u, hall u hvu hdu, hbu⟩
    have hnot_beyond_b : ∀ x : X, x ≠ b → ¬Beyond T.G (T.label a) (T.label b) (T.label x) := by
      intro x hxb hbb
      have hxb_ne : (T.label b : T.V) ≠ T.label x := fun h =>
        hxb (T.label.injective (Subtype.ext h.symm))
      obtain ⟨z, hbz, hdz, _⟩ := exists_child_toward T.isTree.1 hbb hxb_ne
      have hzv : z = v := adj_unique_of_degree_one (degree_label T b) hbz hbv
      subst z; omega
    -- The other child `w` has `cluster T a w = (univ.erase a).erase b`.
    have hother : ∃ w : T.V, T.G.Adj v w ∧ T.G.dist (T.label a) w = 2 ∧ w ≠ T.label b ∧
        ∀ x : X, x ≠ a → x ≠ b → Beyond T.G (T.label a) w (T.label x) := by
      rcases hb_lr with hbl | hbr
      · refine ⟨r, hr, by omega, fun h => hlr (hbl.symm.trans h.symm), fun x hxa hxb => ?_⟩
        obtain ⟨u, rfl | rfl, hbu⟩ := hstep_child x hxa hxb
        · exact False.elim (hnot_beyond_b x hxb (hbl ▸ hbu))
        · exact hbu
      · refine ⟨l, hl, by omega, fun h => hlr (h.trans hbr), fun x hxa hxb => ?_⟩
        obtain ⟨u, rfl | rfl, hbu⟩ := hstep_child x hxa hxb
        · exact hbu
        · exact False.elim (hnot_beyond_b x hxb (hbr ▸ hbu))
    obtain ⟨w, hvw, hdw, hwb, hwall⟩ := hother
    have hcl : cluster T a w = (Finset.univ.erase a).erase b := by
      ext x
      rw [cluster_mem]
      simp only [mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨hxa, hdist⟩
        refine ⟨?_, hxa⟩
        intro hxb
        rw [hxb] at hdist
        have hdw0 : T.G.dist w (T.label b) = 0 := by
          change T.G.dist (T.label a) w + T.G.dist w (T.label b) =
            T.G.dist (T.label a) (T.label b) at hdist
          omega
        have := (T.G.dist_eq_zero_iff_eq_or_not_reachable.mp hdw0).resolve_right
          (fun hn => hn (T.isTree.1 _ _))
        exact hwb this
      · rintro ⟨hxb, hxa⟩
        exact ⟨hxa, hwall x hxa hxb⟩
    exact Finset.mem_image.mpr ⟨w, mem_univ _, hcl⟩
  · intro her
    obtain ⟨v, hav, hcl_v⟩ := exists_root_nbr T a
    have hvne : v ≠ T.label a := hav.ne.symm
    have hdeg3 : T.G.degree v = 3 := T.degree_eq_three v (fun h => by
      obtain ⟨x, hx⟩ := T.label.surjective ⟨v, h⟩
      have hxv : (T.label x : T.V) = v := congrArg Subtype.val hx
      have hd1 : T.G.degree v = 1 := by rw [← hxv]; exact degree_label T x
      obtain ⟨y, hy⟩ : ∃ y : X, y ≠ a ∧ y ≠ x := by
        have hlt : ({a, x} : Finset X).card < (Finset.univ : Finset X).card := by
          have := Finset.card_le_two (a := a) (b := x); rw [card_univ]; omega
        obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨y, by simpa [not_or] using hy⟩
      have hyne : (T.label a : T.V) ≠ T.label y := (label_ne_root T hy.1).symm
      obtain ⟨u, hau, _, hbu⟩ := exists_child_toward T.isTree.1
        (by simp [Beyond] : Beyond T.G (T.label a) (T.label a) (T.label y)) hyne
      have huv : u = v := adj_unique_of_degree_one (degree_label T a) hau hav
      subst u
      have hyne_v : v ≠ T.label y := fun h =>
        hy.2 (T.label.injective (Subtype.ext (h.symm.trans hxv.symm)))
      obtain ⟨z, hvz, hdz, _⟩ := exists_child_toward T.isTree.1 hbu hyne_v
      have hza : z = T.label a := adj_unique_of_degree_one hd1 hvz hav.symm
      subst z
      simp only [SimpleGraph.dist_self] at hdz
      omega)
    obtain ⟨l, r, hlr, hl, hr, hdl, hdr, hall⟩ := two_children T.isTree hdeg3 hvne
    have hne_l : cluster T a l ≠ Finset.univ.erase a := by
      rw [← hcl_v]; exact cluster_child_ne T a hvne hl hdl
    have hne_r : cluster T a r ≠ Finset.univ.erase a := by
      rw [← hcl_v]; exact cluster_child_ne T a hvne hr hdr
    have hsub_l : cluster T a l ⊆ Finset.univ.erase a := by
      rw [← hcl_v]; apply cluster_mono T a
      change T.G.dist (T.label a) v + T.G.dist v l = T.G.dist (T.label a) l
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hl]; omega
    have hsub_r : cluster T a r ⊆ Finset.univ.erase a := by
      rw [← hcl_v]; apply cluster_mono T a
      change T.G.dist (T.label a) v + T.G.dist v r = T.G.dist (T.label a) r
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hr]; omega
    have hmem_l : cluster T a l ∈ clusterSet T a := mem_image.mpr ⟨l, mem_univ _, rfl⟩
    have hmem_r : cluster T a r ∈ clusterSet T a := mem_image.mpr ⟨r, mem_univ _, rfl⟩
    have hls : l ≠ T.label a := fun h => by rw [h, SimpleGraph.dist_self] at hdl; omega
    have hrs : r ≠ T.label a := fun h => by rw [h, SimpleGraph.dist_self] at hdr; omega
    have hdisj_lr : Disjoint (cluster T a l) (cluster T a r) := by
      rw [Finset.disjoint_left]
      intro x hxl hxr
      have hxl' := (cluster_mem T a l x).mp hxl
      have hxr' := (cluster_mem T a r x).mp hxr
      exact hlr (ancestor_unique T.isTree _ _ _ rfl hxl'.2 hxr'.2 (by omega))
    have hunion_lr : cluster T a l ∪ cluster T a r = Finset.univ.erase a := by
      apply Finset.Subset.antisymm (Finset.union_subset hsub_l hsub_r)
      intro x hx
      have hxa : x ≠ a := (mem_erase.mp hx).1
      have hxne : (T.label a : T.V) ≠ T.label x := (label_ne_root T hxa).symm
      obtain ⟨u0, hau0, _, hbu0⟩ := exists_child_toward T.isTree.1
        (by simp [Beyond] : Beyond T.G (T.label a) (T.label a) (T.label x)) hxne
      have hu0v : u0 = v := adj_unique_of_degree_one (degree_label T a) hau0 hav
      subst u0
      have hxne_v : v ≠ T.label x := fun h => by
        have := degree_label T x; rw [← h, hdeg3] at this; omega
      obtain ⟨u, hvu, hdu, hbu⟩ := exists_child_toward T.isTree.1 hbu0 hxne_v
      rcases hall u hvu hdu with hul | hur
      · exact mem_union_left _ ((cluster_mem T a l x).mpr ⟨hxa, hul ▸ hbu⟩)
      · exact mem_union_right _ ((cluster_mem T a r x).mpr ⟨hxa, hur ▸ hbu⟩)
    have hb_mem : b ∈ cluster T a l ∪ cluster T a r := by
      rw [hunion_lr]; exact mem_erase.mpr ⟨hba, mem_univ b⟩
    rcases mem_union.mp hb_mem with hbl | hbr
    · have hdisj : Disjoint ((Finset.univ.erase a).erase b) (cluster T a l) := by
        rcases hH.2.2.2.1 _ her _ hmem_l with h | h | h
        · exfalso
          obtain ⟨y, hy⟩ := cluster_nonempty T a hrs
          have hyl : y ∉ cluster T a l := Finset.disjoint_right.mp hdisj_lr hy
          have hyb : y ≠ b := fun he => hyl (he ▸ hbl)
          have hyS : y ∈ Finset.univ.erase a := hsub_r hy
          exact hyl (h (mem_erase.mpr ⟨hyb, hyS⟩))
        · exfalso; exact (mem_erase.mp (h hbl)).1 rfl
        · exact h
      have hcl_l : cluster T a l = {b} := by
        apply Finset.Subset.antisymm
        · intro x hx
          by_contra hxb
          have hxS := hsub_l hx
          exact Finset.disjoint_left.mp hdisj
            (mem_erase.mpr ⟨by simpa [mem_singleton] using hxb, hxS⟩) hx
        · exact Finset.singleton_subset_iff.mpr hbl
      have hl_eq : l = T.label b :=
        cluster_injective T a hls (label_ne_root T hba) (hcl_l.trans (cluster_label T hba).symm)
      exact ⟨v, hav, hl_eq ▸ hl.symm⟩
    · have hdisj : Disjoint ((Finset.univ.erase a).erase b) (cluster T a r) := by
        rcases hH.2.2.2.1 _ her _ hmem_r with h | h | h
        · exfalso
          obtain ⟨y, hy⟩ := cluster_nonempty T a hls
          have hyr : y ∉ cluster T a r := Finset.disjoint_left.mp hdisj_lr hy
          have hyb : y ≠ b := fun he => hyr (he ▸ hbr)
          have hyS : y ∈ Finset.univ.erase a := hsub_l hy
          exact hyr (h (mem_erase.mpr ⟨hyb, hyS⟩))
        · exfalso; exact (mem_erase.mp (h hbr)).1 rfl
        · exact h
      have hcl_r : cluster T a r = {b} := by
        apply Finset.Subset.antisymm
        · intro x hx
          by_contra hxb
          have hxS := hsub_r hx
          exact Finset.disjoint_left.mp hdisj
            (mem_erase.mpr ⟨by simpa [mem_singleton] using hxb, hxS⟩) hx
        · exact Finset.singleton_subset_iff.mpr hbr
      have hr_eq : r = T.label b :=
        cluster_injective T a hrs (label_ne_root T hba) (hcl_r.trans (cluster_label T hba).symm)
      exact ⟨v, hav, hr_eq ▸ hr.symm⟩

/-- For `n ≥ 4`, `classCherryCount n q` equals `hierCherryCount (univ.erase a) H`. -/
private theorem classCherryCount_eq_hierCherryCount {n : ℕ} (hn : 4 ≤ n) (a : Fin n)
    (q : TreeClass n) :
    classCherryCount n q = hierCherryCount (Finset.univ.erase a) (quotEquivHierarchy a q).1 := by
  classical
  induction q using Quot.ind with
  | mk T =>
    change cherryCount T = hierCherryCount (Finset.univ.erase a) (clusterSet T a)
    rw [cherryCount_eq_sum]
    let S : Finset (Fin n) := Finset.univ.erase a
    let H : Finset (Finset (Fin n)) := clusterSet T a
    have hH : IsBinaryHierarchy S H := isBinaryHierarchy_clusterSet T a
    have hScard : S.card = n - 1 := by
      rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    -- Split 2-element subsets of `Fin n` into those not containing `a` and those containing `a`.
    let P2 := (Finset.univ : Finset (Fin n)).powersetCard 2
    rw [← sum_filter_add_sum_filter_not P2 (fun s => a ∉ s)]
    unfold hierCherryCount
    congr 1
    · -- Cherries not containing `a` correspond bijectively to `C ∈ H` with `C.card = 2`.
      rw [← sum_filter]
      have heq : (P2.filter fun s => a ∉ s).filter (cherryAt T) =
          H.filter (fun C => C.card = 2) := by
        ext s
        simp only [P2, mem_filter, mem_powersetCard, subset_univ, true_and]
        constructor
        · rintro ⟨⟨hs2, has⟩, hch⟩
          obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hs2
          have hba : b ≠ a := fun h => has (h ▸ mem_insert_self b {c})
          have hca : c ≠ a := fun h => has (h ▸ mem_insert_of_mem (mem_singleton_self c))
          have hch' : ∃ v, T.G.Adj (T.label b : T.V) v ∧ T.G.Adj (T.label c : T.V) v := by
            obtain ⟨v, hv⟩ := hch
            exact ⟨v, hv b (mem_insert_self _ _), hv c (mem_insert_of_mem (mem_singleton_self _))⟩
          exact ⟨(cherry_iff_cluster T a b c hba hca hbc (by simpa using hn)).mp hch',
            Finset.card_pair hbc⟩
        · rintro ⟨hsH, hs2⟩
          obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hs2
          have hsub := (hH.2.1 {b, c} hsH).2
          have hba : b ≠ a := (mem_erase.mp (hsub (mem_insert_self b {c}))).1
          have hca : c ≠ a := (mem_erase.mp (hsub (mem_insert_of_mem (mem_singleton_self c)))).1
          have has : a ∉ ({b, c} : Finset (Fin n)) := by
            simp [hba.symm, hca.symm]
          have hch' := (cherry_iff_cluster T a b c hba hca hbc (by simpa using hn)).mpr hsH
          obtain ⟨v, hbv, hcv⟩ := hch'
          refine ⟨⟨Finset.card_pair hbc, has⟩, ⟨v, fun x hx => ?_⟩⟩
          rcases mem_insert.mp hx with rfl | hx
          · exact hbv
          · exact (mem_singleton.mp hx) ▸ hcv
      rw [sum_filter, ← sum_filter, heq, sum_const, smul_eq_mul, mul_one]
    · -- Cherries containing `a` correspond bijectively to `C ∈ H` with `C.card = S.card - 1`.
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      apply Finset.card_nbij (fun s => S \ s)
      · intro s hs
        obtain ⟨hs1, hch⟩ := mem_filter.mp hs
        obtain ⟨hsP, hna⟩ := mem_filter.mp hs1
        have has : a ∈ s := by simpa using hna
        have hs2 : s.card = 2 := (mem_powersetCard.mp hsP).2
        have her : (s.erase a).card = 1 := by rw [card_erase_of_mem has, hs2]
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp her
        have hba : b ≠ a := (mem_erase.mp (hb ▸ mem_singleton_self b)).1
        have hbs : b ∈ s := (mem_erase.mp (hb ▸ mem_singleton_self b)).2
        have hs_eq : s = {a, b} := by
          rw [← insert_erase has, hb]
        have hSdiff : S \ s = S.erase b := by
          ext x
          simp only [Finset.mem_sdiff, mem_erase, hs_eq, mem_insert, mem_singleton, S, mem_univ,
            and_true, not_or]
          tauto
        dsimp
        rw [hSdiff]
        have hch' : ∃ v, T.G.Adj (T.label a : T.V) v ∧ T.G.Adj (T.label b : T.V) v := by
          obtain ⟨v, hv⟩ := hch
          exact ⟨v, hv a has, hv b hbs⟩
        refine mem_filter.mpr ⟨(cherry_root_iff_erase T a b hba (by simpa using hn)).mp hch', ?_⟩
        rw [card_erase_of_mem (mem_erase.mpr ⟨hba, mem_univ b⟩)]
      · intro s₁ hs₁ s₂ hs₂ heq
        dsimp at heq
        have has₁ : a ∈ s₁ := by simpa using (mem_filter.mp (mem_filter.mp hs₁).1).2
        have has₂ : a ∈ s₂ := by simpa using (mem_filter.mp (mem_filter.mp hs₂).1).2
        ext x
        by_cases hxa : x = a
        · subst hxa; exact iff_of_true has₁ has₂
        · have hxS : x ∈ S := mem_erase.mpr ⟨hxa, mem_univ x⟩
          have h1 : x ∈ S \ s₁ ↔ x ∈ S \ s₂ := by rw [heq]
          simp only [Finset.mem_sdiff, hxS, true_and] at h1
          tauto
      · intro C hC
        obtain ⟨hCH, hCc⟩ := mem_filter.mp hC
        obtain ⟨b, hbS, rfl⟩ := exists_erase_of_card_pred hH hCH hCc (by omega)
        have hba : b ≠ a := (mem_erase.mp hbS).1
        have hch' := (cherry_root_iff_erase T a b hba (by simpa using hn)).mpr hCH
        obtain ⟨v, hav, hbv⟩ := hch'
        refine ⟨{a, b}, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨subset_univ _, Finset.card_pair hba.symm⟩, by simp⟩, ⟨v, fun x hx => ?_⟩⟩, ?_⟩
        · rcases mem_insert.mp hx with rfl | hx
          · exact hav
          · exact (mem_singleton.mp hx) ▸ hbv
        · dsimp
          ext x
          simp only [Finset.mem_sdiff, mem_erase, mem_insert, mem_singleton, S, mem_univ, and_true,
            not_or]
          tauto

/-- Insert a fresh leaf `x ∉ S` onto the edge above cluster `C ∈ H` in a binary hierarchy `H`. -/
private def insertLeaf {α : Type*} [DecidableEq α] (x : α) (H : Finset (Finset α))
    (C : Finset α) : Finset (Finset α) :=
  insert {x} (insert (insert x C) (H.image fun D => if C ⊂ D then insert x D else D))

/-- Delete leaf `x` from a binary hierarchy `H'` on `insert x S`. -/
private def deleteLeaf {α : Type*} [DecidableEq α] (x : α)
    (H' : Finset (Finset α)) : Finset (Finset α) :=
  (H'.image fun D => D.erase x).erase ∅

private theorem not_mem_of_mem_hierarchy {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) {x : α} (hx : x ∉ S)
    {D : Finset α} (hD : D ∈ H) : x ∉ D :=
  fun h => hx ((hH.2.1 D hD).2 h)

private theorem insertLeaf_valid {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) {x : α} (hx : x ∉ S)
    {C : Finset α} (hC : C ∈ H) :
    IsBinaryHierarchy (insert x S) (insertLeaf x H C) := by
  have hmem (E : Finset α) : E ∈ insertLeaf x H C ↔
      E = {x} ∨ E = insert x C ∨ ∃ D ∈ H, (if C ⊂ D then insert x D else D) = E := by
    simp [insertLeaf]
  have hnot (D : Finset α) (hD : D ∈ H) : x ∉ D := not_mem_of_mem_hierarchy hH hx hD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `insert x S ∈ insertLeaf x H C`
    apply (hmem _).mpr
    by_cases hCS : C = S
    · exact Or.inr (Or.inl (by rw [hCS]))
    · right; right
      refine ⟨S, hH.1, ?_⟩
      have hss : C ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨(hH.2.1 C hC).2, hCS⟩
      simp [hss]
  · -- Every cluster is nonempty and subset of `insert x S`.
    intro E hE
    rcases (hmem E).mp hE with rfl | rfl | ⟨D, hD, rfl⟩
    · exact ⟨singleton_nonempty x, singleton_subset_iff.mpr (mem_insert_self x S)⟩
    · exact ⟨insert_nonempty x C, insert_subset_insert x (hH.2.1 C hC).2⟩
    · split_ifs
      · exact ⟨insert_nonempty x D, insert_subset_insert x (hH.2.1 D hD).2⟩
      · exact ⟨(hH.2.1 D hD).1, (hH.2.1 D hD).2.trans (subset_insert x S)⟩
  · -- Every singleton `{y}` (`y ∈ insert x S`) is in `insertLeaf x H C`.
    intro y hy
    apply (hmem _).mpr
    rcases mem_insert.mp hy with rfl | hyS
    · exact Or.inl rfl
    · right; right
      refine ⟨{y}, hH.2.2.1 y hyS, ?_⟩
      have hnot_ss : ¬(C ⊂ {y}) := by
        intro hss
        have hlt := Finset.card_lt_card hss
        have hpos := (hH.2.1 C hC).1.card_pos
        rw [card_singleton] at hlt; omega
      simp [hnot_ss]
  · -- Laminarity of `insertLeaf x H C`.
    intro E hE F hF
    have hE' := (hmem E).mp hE
    have hF' := (hmem F).mp hF
    -- Helper: if `x ∈ A` then `{x} ⊆ A`, else `Disjoint {x} A`.
    have hsing : ∀ A : Finset α, {x} ⊆ A ∨ A ⊆ {x} ∨ Disjoint {x} A := fun A => by
      by_cases h : x ∈ A
      · exact Or.inl (singleton_subset_iff.mpr h)
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr h))
    rcases hE' with rfl | rfl | ⟨D, hD, rfl⟩
    · exact hsing F
    · rcases hF' with rfl | rfl | ⟨G, hG, rfl⟩
      · exact Or.inr (Or.inl (singleton_subset_iff.mpr (mem_insert_self x C)))
      · exact Or.inl Subset.rfl
      · split_ifs with hCG
        · exact Or.inl (insert_subset_insert x hCG.1)
        · rcases hH.2.2.2.1 C hC G hG with h | h | h
          · have hCG_eq : C = G := Finset.Subset.antisymm h (by
              by_contra hns
              exact hCG (Finset.ssubset_iff_subset_ne.mpr ⟨h, fun he => hns he.symm.subset⟩))
            exact Or.inr (Or.inl (hCG_eq ▸ subset_insert x C))
          · exact Or.inr (Or.inl (h.trans (subset_insert x C)))
          · exact Or.inr (Or.inr (Finset.disjoint_insert_left.mpr ⟨hnot G hG, h⟩))
    · rcases hF' with rfl | rfl | ⟨G, hG, rfl⟩
      · rcases hsing _ with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · split_ifs with hCD
        · exact Or.inr (Or.inl (insert_subset_insert x hCD.1))
        · rcases hH.2.2.2.1 C hC D hD with h | h | h
          · have hCD_eq : C = D := Finset.Subset.antisymm h (by
              by_contra hns
              exact hCD (Finset.ssubset_iff_subset_ne.mpr ⟨h, fun he => hns he.symm.subset⟩))
            exact Or.inl (hCD_eq ▸ subset_insert x C)
          · exact Or.inl (h.trans (subset_insert x C))
          · exact Or.inr (Or.inr (Finset.disjoint_insert_right.mpr ⟨hnot D hD, h.symm⟩))
      · split_ifs with hCD hCG hCG
        · rcases hH.2.2.2.1 D hD G hG with h | h | h
          · exact Or.inl (insert_subset_insert x h)
          · exact Or.inr (Or.inl (insert_subset_insert x h))
          · exfalso
            obtain ⟨y, hy⟩ := (hH.2.1 C hC).1
            exact Finset.disjoint_left.mp h (hCD.1 hy) (hCG.1 hy)
        · rcases hH.2.2.2.1 D hD G hG with h | h | h
          · exfalso; exact hCG (lt_of_lt_of_le hCD h)
          · exact Or.inr (Or.inl (h.trans (subset_insert x D)))
          · exact Or.inr (Or.inr (Finset.disjoint_insert_left.mpr ⟨hnot G hG, h⟩))
        · rcases hH.2.2.2.1 D hD G hG with h | h | h
          · exact Or.inl (h.trans (subset_insert x G))
          · exfalso; exact hCD (lt_of_lt_of_le hCG h)
          · exact Or.inr (Or.inr (Finset.disjoint_insert_right.mpr ⟨hnot D hD, h⟩))
        · exact hH.2.2.2.1 D hD G hG
  · -- Binary split property of `insertLeaf x H C`.
    intro E hE hEcard
    rcases (hmem E).mp hE with rfl | rfl | ⟨D, hD, rfl⟩
    · simp at hEcard
    · refine ⟨{x}, (hmem _).mpr (Or.inl rfl), C, (hmem _).mpr (Or.inr (Or.inr ⟨C, hC, by simp⟩)),
        Finset.disjoint_singleton_left.mpr (hnot C hC), by simp⟩
    · split_ifs at hEcard ⊢ with hCD
      · have hDgt : 1 < D.card := by
          have := (hH.2.1 C hC).1.card_pos
          have := Finset.card_lt_card hCD
          omega
        obtain ⟨D₁, hD₁, D₂, hD₂, hdisj, hunion⟩ := hH.2.2.2.2 D hD hDgt
        -- `C` must be a subset of either `D₁` or `D₂` (by laminarity, since `C ⊂ D`).
        have hC_side : C ⊆ D₁ ∨ C ⊆ D₂ := by
          rcases hH.2.2.2.1 C hC D₁ hD₁ with h | h | h
          · exact Or.inl h
          · rcases hH.2.2.2.1 C hC D₂ hD₂ with h2 | h2 | h2
            · exfalso
              obtain ⟨y, hy⟩ := (hH.2.1 D₁ hD₁).1
              exact Finset.disjoint_left.mp hdisj hy (h2 (h hy))
            · exfalso
              have : D ⊆ C := hunion ▸ Finset.union_subset h h2
              exact hCD.2 this
            · have hsub1 : C ⊆ D₁ := fun y hy => by
                have hyD := hCD.1 hy
                rw [← hunion, mem_union] at hyD
                exact hyD.resolve_right (Finset.disjoint_left.mp h2 hy)
              exact Or.inl hsub1
          · right
            intro y hy
            have hyD := hCD.1 hy
            rw [← hunion, mem_union] at hyD
            exact hyD.resolve_left (Finset.disjoint_left.mp h hy)
        rcases hC_side with hC1 | hC2
        · have hmem1 : insert x D₁ ∈ insertLeaf x H C := by
            apply (hmem _).mpr
            by_cases hC1eq : C = D₁
            · exact Or.inr (Or.inl (by rw [hC1eq]))
            · exact Or.inr (Or.inr ⟨D₁, hD₁, by
                rw [ite_eq_left (Finset.ssubset_iff_subset_ne.mpr ⟨hC1, hC1eq⟩)]⟩)
          have hnotC2 : ¬(C ⊂ D₂) := fun hss => by
            obtain ⟨y, hy⟩ := (hH.2.1 C hC).1
            exact Finset.disjoint_left.mp hdisj (hC1 hy) (hss.1 hy)
          have hmem2 : D₂ ∈ insertLeaf x H C :=
            (hmem _).mpr (Or.inr (Or.inr ⟨D₂, hD₂, by rw [ite_eq_right hnotC2]⟩))
          refine ⟨insert x D₁, hmem1, D₂, hmem2,
            Finset.disjoint_insert_left.mpr ⟨hnot D₂ hD₂, hdisj⟩, by rw [insert_union, hunion]⟩
        · have hmem2 : insert x D₂ ∈ insertLeaf x H C := by
            apply (hmem _).mpr
            by_cases hC2eq : C = D₂
            · exact Or.inr (Or.inl (by rw [hC2eq]))
            · exact Or.inr (Or.inr ⟨D₂, hD₂, by
                rw [ite_eq_left (Finset.ssubset_iff_subset_ne.mpr ⟨hC2, hC2eq⟩)]⟩)
          have hnotC1 : ¬(C ⊂ D₁) := fun hss => by
            obtain ⟨y, hy⟩ := (hH.2.1 C hC).1
            exact Finset.disjoint_left.mp hdisj (hss.1 hy) (hC2 hy)
          have hmem1 : D₁ ∈ insertLeaf x H C :=
            (hmem _).mpr (Or.inr (Or.inr ⟨D₁, hD₁, by rw [ite_eq_right hnotC1]⟩))
          refine ⟨D₁, hmem1, insert x D₂, hmem2,
            Finset.disjoint_insert_right.mpr ⟨hnot D₁ hD₁, hdisj⟩, by rw [union_insert, hunion]⟩
      · obtain ⟨D₁, hD₁, D₂, hD₂, hdisj, hunion⟩ := hH.2.2.2.2 D hD hEcard
        have hnot1 : ¬(C ⊂ D₁) := fun hss => hCD (lt_of_lt_of_le hss (hunion ▸ subset_union_left))
        have hnot2 : ¬(C ⊂ D₂) := fun hss => hCD (lt_of_lt_of_le hss (hunion ▸ subset_union_right))
        refine ⟨D₁, (hmem _).mpr (Or.inr (Or.inr ⟨D₁, hD₁, by rw [ite_eq_right hnot1]⟩)),
          D₂, (hmem _).mpr (Or.inr (Or.inr ⟨D₂, hD₂, by rw [ite_eq_right hnot2]⟩)),
          hdisj, hunion⟩

/-- Deleting `x` from `insertLeaf x H C` recovers `H`. -/
private theorem deleteLeaf_insertLeaf {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) {x : α} (hx : x ∉ S)
    {C : Finset α} (hC : C ∈ H) :
    deleteLeaf x (insertLeaf x H C) = H := by
  have hnot (D : Finset α) (hD : D ∈ H) : x ∉ D := not_mem_of_mem_hierarchy hH hx hD
  ext E
  simp only [deleteLeaf, insertLeaf, mem_erase, mem_image, mem_insert]
  constructor
  · rintro ⟨hEne, A, rfl | rfl | ⟨D, hD, rfl⟩, rfl⟩
    · simp at hEne
    · simpa [erase_insert (hnot C hC)] using hC
    · split_ifs
      · simpa [erase_insert (hnot D hD)] using hD
      · simpa [erase_eq_of_notMem (hnot D hD)] using hD
  · intro hE
    refine ⟨(hH.2.1 E hE).1.ne_empty, if C ⊂ E then insert x E else E,
      Or.inr (Or.inr ⟨E, hE, rfl⟩), ?_⟩
    split_ifs
    · exact erase_insert (hnot E hE)
    · exact erase_eq_of_notMem (hnot E hE)

/-- `insertLeaf x` is injective on pairs `(H, C)` with `C ∈ H`. -/
private theorem insertLeaf_injective {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∉ S) {H₁ H₂ : Finset (Finset α)} (hH₁ : IsBinaryHierarchy S H₁)
    (hH₂ : IsBinaryHierarchy S H₂) {C₁ C₂ : Finset α} (hC₁ : C₁ ∈ H₁) (hC₂ : C₂ ∈ H₂)
    (heq : insertLeaf x H₁ C₁ = insertLeaf x H₂ C₂) :
    H₁ = H₂ ∧ C₁ = C₂ := by
  have hHeq : H₁ = H₂ := by
    rw [← deleteLeaf_insertLeaf hH₁ hx hC₁, heq, deleteLeaf_insertLeaf hH₂ hx hC₂]
  subst hHeq
  refine ⟨rfl, ?_⟩
  -- `insert x C₁` is the unique minimal cluster in `insertLeaf x H₁ C₁` strictly containing `{x}`.
  have hmin : ∀ C ∈ H₁, ∀ E ∈ insertLeaf x H₁ C, x ∈ E → E ≠ {x} → insert x C ⊆ E := by
    intro C hC E hE hxE hne
    simp only [insertLeaf, mem_insert, mem_image] at hE
    rcases hE with rfl | rfl | ⟨D, hD, rfl⟩
    · exact False.elim (hne rfl)
    · exact Subset.rfl
    · split_ifs at hxE ⊢ with hCD
      · exact insert_subset_insert x hCD.1
      · exact False.elim (not_mem_of_mem_hierarchy hH₁ hx hD hxE)
  have h1in2 : insert x C₁ ∈ insertLeaf x H₁ C₂ := by
    rw [← heq]; simp [insertLeaf]
  have h2in1 : insert x C₂ ∈ insertLeaf x H₁ C₁ := by
    rw [heq]; simp [insertLeaf]
  have hne1 : insert x C₁ ≠ {x} := fun h => by
    obtain ⟨y, hy⟩ := (hH₁.2.1 C₁ hC₁).1
    have := mem_singleton.mp (h ▸ mem_insert_of_mem hy)
    exact not_mem_of_mem_hierarchy hH₁ hx hC₁ (this ▸ hy)
  have hne2 : insert x C₂ ≠ {x} := fun h => by
    obtain ⟨y, hy⟩ := (hH₁.2.1 C₂ hC₂).1
    have := mem_singleton.mp (h ▸ mem_insert_of_mem hy)
    exact not_mem_of_mem_hierarchy hH₁ hx hC₂ (this ▸ hy)
  have hsub1 := hmin C₂ hC₂ (insert x C₁) h1in2 (mem_insert_self x C₁) hne1
  have hsub2 := hmin C₁ hC₁ (insert x C₂) h2in1 (mem_insert_self x C₂) hne2
  have hins_eq : insert x C₁ = insert x C₂ := Finset.Subset.antisymm hsub2 hsub1
  have hnot1 := not_mem_of_mem_hierarchy hH₁ hx hC₁
  have hnot2 := not_mem_of_mem_hierarchy hH₁ hx hC₂
  rw [← erase_insert hnot1, hins_eq, erase_insert hnot2]

/-- Every binary hierarchy `H'` on `insert x S` (`x ∉ S`, `S.Nonempty`) is `insertLeaf x H C`
for some binary hierarchy `H` on `S` and `C ∈ H`. -/
private theorem insertLeaf_surjective {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) {x : α} (hx : x ∉ S) {H' : Finset (Finset α)}
    (hH' : IsBinaryHierarchy (insert x S) H') :
    ∃ H : Finset (Finset α), ∃ C : Finset α,
      IsBinaryHierarchy S H ∧ C ∈ H ∧ insertLeaf x H C = H' := by
  classical
  -- Pick a minimal cluster `P ∈ H'` with `x ∈ P` and `1 < P.card`.
  let above := H'.filter fun D => x ∈ D ∧ 1 < D.card
  have habove_ne : above.Nonempty := by
    refine ⟨insert x S, mem_filter.mpr ⟨hH'.1, mem_insert_self x S, ?_⟩⟩
    rw [card_insert_of_notMem hx]; have := hS.card_pos; omega
  obtain ⟨P, hP_mem, hP_min⟩ := exists_min_image above Finset.card habove_ne
  obtain ⟨hPH', hxP, hPgt⟩ := mem_filter.mp hP_mem
  obtain ⟨D₁, hD₁, D₂, hD₂, hdisj, hunion⟩ := hH'.2.2.2.2 P hPH' hPgt
  -- One of `D₁, D₂` contains `x`, and by minimality of `P` it must be `{x}`.
  have hsplitP : ∃ C ∈ H', x ∉ C ∧ insert x C = P := by
    have hxU : x ∈ D₁ ∪ D₂ := hunion ▸ hxP
    rcases mem_union.mp hxU with hx1 | hx2
    · have hD₁_card : D₁.card = 1 := by
        have hpos := (hH'.2.1 D₁ hD₁).1.card_pos
        by_contra hne1
        have hlt : D₁.card < P.card := by
          rw [← hunion, card_union_of_disjoint hdisj]; have := (hH'.2.1 D₂ hD₂).1.card_pos; omega
        have := hP_min D₁ (mem_filter.mpr ⟨hD₁, hx1, by omega⟩)
        omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hD₁_card
      have hyx : y = x := (mem_singleton.mp (hy ▸ hx1)).symm
      subst y
      refine ⟨D₂, hD₂, Finset.disjoint_left.mp hdisj (hy ▸ mem_singleton_self x), ?_⟩
      rw [← hunion, hy, singleton_union]
    · have hD₂_card : D₂.card = 1 := by
        have hpos := (hH'.2.1 D₂ hD₂).1.card_pos
        by_contra hne1
        have hlt : D₂.card < P.card := by
          rw [← hunion, card_union_of_disjoint hdisj]; have := (hH'.2.1 D₁ hD₁).1.card_pos; omega
        have := hP_min D₂ (mem_filter.mpr ⟨hD₂, hx2, by omega⟩)
        omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hD₂_card
      have hyx : y = x := (mem_singleton.mp (hy ▸ hx2)).symm
      subst y
      refine ⟨D₁, hD₁, Finset.disjoint_right.mp hdisj (hy ▸ mem_singleton_self x), ?_⟩
      rw [← hunion, hy, union_singleton]
  obtain ⟨C, hCH', hxC, hPC⟩ := hsplitP
  let H := deleteLeaf x H'
  have hH_mem (E : Finset α) : E ∈ H ↔ E ≠ ∅ ∧ ∃ D ∈ H', D.erase x = E := by
    simp [H, deleteLeaf]
  have hP_sub : ∀ D ∈ H', x ∈ D → D ≠ {x} → P ⊆ D := by
    intro D hDH' hxD hne
    have hDgt : 1 < D.card := by
      have hpos := (hH'.2.1 D hDH').1.card_pos
      by_contra hle
      have h1 : D.card = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      have : y = x := (mem_singleton.mp (hy ▸ hxD)).symm
      exact hne (by rw [hy, this])
    rcases hH'.2.2.2.1 P hPH' D hDH' with h | h | h
    · exact h
    · have hle := hP_min D (mem_filter.mpr ⟨hDH', hxD, hDgt⟩)
      exact (Finset.eq_of_subset_of_card_le h hle).symm.subset
    · exact False.elim (Finset.disjoint_left.mp h hxP hxD)
  have hH_valid : IsBinaryHierarchy S H := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (hH_mem S).mpr ⟨hS.ne_empty, insert x S, hH'.1, erase_insert hx⟩
    · intro E hE
      obtain ⟨hEne, D, hDH', rfl⟩ := (hH_mem E).mp hE
      refine ⟨nonempty_iff_ne_empty.mpr hEne, fun y hy => ?_⟩
      have hsub := (hH'.2.1 D hDH').2 (mem_of_mem_erase hy)
      exact (mem_insert.mp hsub).resolve_left (mem_erase.mp hy).1
    · intro y hy
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      exact (hH_mem {y}).mpr ⟨singleton_ne_empty y, {y},
        hH'.2.2.1 y (mem_insert_of_mem hy), erase_eq_of_notMem (by simp [hyx.symm])⟩
    · intro E hE F hF
      obtain ⟨_, D, hDH', rfl⟩ := (hH_mem E).mp hE
      obtain ⟨_, G, hGH', rfl⟩ := (hH_mem F).mp hF
      rcases hH'.2.2.2.1 D hDH' G hGH' with h | h | h
      · exact Or.inl (erase_subset_erase x h)
      · exact Or.inr (Or.inl (erase_subset_erase x h))
      · exact Or.inr (Or.inr (h.mono (erase_subset _ _) (erase_subset _ _)))
    · intro E hE hEgt
      obtain ⟨_, D, hDH', rfl⟩ := (hH_mem E).mp hE
      have hDgt : 1 < D.card := lt_of_lt_of_le hEgt (card_le_card (erase_subset x D))
      -- If `D = P`, then `D.erase x = C`, so split `C` instead!
      by_cases hDP : D = P
      · subst D
        have hCeq : P.erase x = C := by rw [← hPC, erase_insert hxC]
        rw [hCeq] at hEgt ⊢
        obtain ⟨C₁, hC₁, C₂, hC₂, hdisjC, hunionC⟩ := hH'.2.2.2.2 C hCH' hEgt
        have hx1 : x ∉ C₁ := fun h => hxC (hunionC ▸ mem_union_left C₂ h)
        have hx2 : x ∉ C₂ := fun h => hxC (hunionC ▸ mem_union_right C₁ h)
        refine ⟨C₁, (hH_mem C₁).mpr ⟨(hH'.2.1 C₁ hC₁).1.ne_empty, C₁, hC₁,
          erase_eq_of_notMem hx1⟩,
          C₂, (hH_mem C₂).mpr ⟨(hH'.2.1 C₂ hC₂).1.ne_empty, C₂, hC₂,
          erase_eq_of_notMem hx2⟩, hdisjC, hunionC⟩
      · obtain ⟨E₁, hE₁, E₂, hE₂, hdisjE, hunionE⟩ := hH'.2.2.2.2 D hDH' hDgt
        have hne_pair : ∀ F G : Finset α, F ∈ H' → G ∈ H' → Disjoint F G → F ∪ G = D →
            F.erase x ≠ ∅ := by
          intro F G hFH' hGH' hFG hFGu hempty
          have hFx : F = {x} := Finset.Subset.antisymm
            (fun y hy => by
              by_contra hyx
              have : y ∈ F.erase x := mem_erase.mpr ⟨by simpa using hyx, hy⟩
              simp [hempty] at this)
            (by
              obtain ⟨y, hy⟩ := (hH'.2.1 F hFH').1
              by_cases hyx : y = x
              · exact singleton_subset_iff.mpr (hyx ▸ hy)
              · have : y ∈ F.erase x := mem_erase.mpr ⟨hyx, hy⟩
                simp [hempty] at this)
          have hxD : x ∈ D := hFGu ▸ mem_union_left G (hFx ▸ mem_singleton_self x)
          have hPD : P ⊆ D := hP_sub D hDH' hxD (fun h => by rw [h] at hDgt; simp at hDgt)
          have hxG : x ∉ G := Finset.disjoint_left.mp hFG (hFx ▸ mem_singleton_self x)
          rcases hH'.2.2.2.1 P hPH' G hGH' with h | h | h
          · exact hxG (h hxP)
          · have hDP_sub : D ⊆ P := by
              rw [← hFGu, hFx]
              exact Finset.union_subset (singleton_subset_iff.mpr hxP) h
            exact hDP (Finset.Subset.antisymm hDP_sub hPD)
          · obtain ⟨y, hy⟩ := (hH'.2.1 C hCH').1
            have hyP : y ∈ P := hPC ▸ mem_insert_of_mem hy
            have hyD : y ∈ D := hPD hyP
            rw [← hFGu, hFx, mem_union, mem_singleton] at hyD
            rcases hyD with rfl | hyG
            · exact hxC hy
            · exact Finset.disjoint_left.mp h hyP hyG
        have hne1 : E₁.erase x ≠ ∅ := hne_pair E₁ E₂ hE₁ hE₂ hdisjE hunionE
        have hne2 : E₂.erase x ≠ ∅ :=
          hne_pair E₂ E₁ hE₂ hE₁ hdisjE.symm (by rw [union_comm]; exact hunionE)
        refine ⟨E₁.erase x, (hH_mem _).mpr ⟨hne1, E₁, hE₁, rfl⟩,
          E₂.erase x, (hH_mem _).mpr ⟨hne2, E₂, hE₂, rfl⟩,
          hdisjE.mono (erase_subset _ _) (erase_subset _ _),
          by rw [← erase_union_distrib, hunionE]⟩
  have hC_mem : C ∈ H :=
    (hH_mem C).mpr ⟨(hH'.2.1 C hCH').1.ne_empty, C, hCH', erase_eq_of_notMem hxC⟩
  refine ⟨H, C, hH_valid, hC_mem, ?_⟩
  ext E
  simp only [insertLeaf, mem_insert, mem_image]
  constructor
  · rintro (rfl | rfl | ⟨D, hD, rfl⟩)
    · exact hH'.2.2.1 x (mem_insert_self x S)
    · rw [hPC]; exact hPH'
    · obtain ⟨_, F, hFH', rfl⟩ := (hH_mem D).mp hD
      split_ifs with hCF
      · by_cases hxF : x ∈ F
        · rwa [insert_erase hxF]
        · exfalso
          rw [erase_eq_of_notMem hxF] at hCF
          rcases hH'.2.2.2.1 P hPH' F hFH' with h | h | h
          · exact hxF (h hxP)
          · exact hCF.2 (fun y hy => by
              have := h hy
              rw [← hPC, mem_insert] at this
              exact this.resolve_left fun hyx => hxF (hyx ▸ hy))
          · obtain ⟨y, hy⟩ := (hH'.2.1 C hCH').1
            exact Finset.disjoint_left.mp h (hPC ▸ mem_insert_of_mem hy) (hCF.1 hy)
      · by_cases hxF : x ∈ F
        · have hFne : F ≠ {x} := fun h => by
            rw [h, erase_singleton] at hD; exact ((hH_mem _).mp hD).1 rfl
          have hPF : P ⊆ F := hP_sub F hFH' hxF hFne
          have hCF_sub : C ⊆ F.erase x := by
            intro y hy
            exact mem_erase.mpr ⟨fun hyx => hxC (hyx ▸ hy), hPF (hPC ▸ mem_insert_of_mem hy)⟩
          have hCF_eq : C = F.erase x := Finset.Subset.antisymm hCF_sub (by
            by_contra hns
            exact hCF (Finset.ssubset_iff_subset_ne.mpr
              ⟨hCF_sub, fun he => hns he.symm.subset⟩))
          rw [← hCF_eq]; exact hCH'
        · rwa [erase_eq_of_notMem hxF]
  · intro hEH'
    by_cases hEx : E = {x}
    · exact Or.inl hEx
    · by_cases hEP : E = P
      · exact Or.inr (Or.inl (hEP.trans hPC.symm))
      · right; right
        by_cases hxE : x ∈ E
        · have hPE : P ⊆ E := hP_sub E hEH' hxE hEx
          have hPE_ss : P ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hPE, fun h => hEP h.symm⟩
          have hCE_ss : C ⊂ E.erase x := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro y hy
              exact mem_erase.mpr ⟨fun hyx => hxC (hyx ▸ hy), hPE (hPC ▸ mem_insert_of_mem hy)⟩
            · intro h
              have : P = E := by
                rw [← hPC, h, insert_erase hxE]
              exact hEP this.symm
          have hEne : E.erase x ≠ ∅ := fun h => by
            obtain ⟨y, hy⟩ := (hH'.2.1 C hCH').1
            have := hCE_ss.1 hy; simp [h] at this
          refine ⟨E.erase x, (hH_mem _).mpr ⟨hEne, E, hEH', rfl⟩, ?_⟩
          rw [ite_eq_left hCE_ss, insert_erase hxE]
        · have hEne : E ≠ ∅ := (hH'.2.1 E hEH').1.ne_empty
          have hnot_ss : ¬(C ⊂ E) := by
            intro hCE
            rcases hH'.2.2.2.1 P hPH' E hEH' with h | h | h
            · exact hxE (h hxP)
            · exact hCE.2 (fun y hy => by
                have := h hy
                rw [← hPC, mem_insert] at this
                exact this.resolve_left fun hyx => hxE (hyx ▸ hy))
            · obtain ⟨y, hy⟩ := (hH'.2.1 C hCH').1
              exact Finset.disjoint_left.mp h (hPC ▸ mem_insert_of_mem hy) (hCE.1 hy)
          refine ⟨E, (hH_mem E).mpr ⟨hEne, E, hEH', erase_eq_of_notMem hxE⟩, ?_⟩
          rw [ite_eq_right hnot_ss]

/-- Predicate that leaf `b ∈ S` belongs to some cherry of the tree corresponding to `H` on `S`. -/
private def IsCherryLeaf {α : Type*} [DecidableEq α] (S : Finset α)
    (H : Finset (Finset α)) (b : α) : Prop :=
  (∃ C ∈ H, C.card = 2 ∧ b ∈ C) ∨ S.erase b ∈ H

/-- Predicate that the root leaf `a ∉ S` belongs to a cherry of the tree corresponding to `H`. -/
private def IsRootCherry {α : Type*} (S : Finset α)
    (H : Finset (Finset α)) : Prop :=
  ∃ C ∈ H, C.card = S.card - 1

/-- Predicate that inserting a new leaf at `C ∈ H` increases `hierCherryCount` by `1`. -/
private def IncreasesCherry {α : Type*} [DecidableEq α] (S : Finset α)
    (H : Finset (Finset α)) (C : Finset α) : Prop :=
  (C = S ∧ ¬IsRootCherry S H) ∨ (∃ b ∈ S, C = {b} ∧ ¬IsCherryLeaf S H b)

open Classical in
/-- Effect of `insertLeaf x H C` on `hierCherryCount` for `|S| ≥ 3`. -/
private theorem hierCherryCount_insertLeaf {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H)
    {x : α} (hx : x ∉ S) {C : Finset α} (hC : C ∈ H) :
    hierCherryCount (insert x S) (insertLeaf x H C) =
      hierCherryCount S H + if IncreasesCherry S H C then 1 else 0 := by
  classical
  have hnot (D : Finset α) (hD : D ∈ H) : x ∉ D := not_mem_of_mem_hierarchy hH hx hD
  have hS_ins : (insert x S).card - 1 = S.card := by
    rw [card_insert_of_notMem hx]; omega
  -- Helper: compute the image map `f D = if C ⊂ D then insert x D else D` is injective on `H`,
  -- and its image is disjoint from `{{x}, insert x C}` (since `x ∉ D` for `D ∈ H` and `C ⊂ D`
  -- implies `D.card > C.card`, so `insert x D ≠ insert x C` and `insert x D ≠ {x}`).
  let f : Finset α → Finset α := fun D => if C ⊂ D then insert x D else D
  have hf_inj : Set.InjOn f H := by
    intro D₁ hD₁ D₂ hD₂ heq
    dsimp only [f] at heq
    split_ifs at heq with h1 h2
    · rw [← erase_insert (hnot D₁ hD₁), heq, erase_insert (hnot D₂ hD₂)]
    · exfalso; exact hnot D₂ hD₂ (heq ▸ mem_insert_self x D₁)
    · exfalso; exact hnot D₁ hD₁ (heq.symm ▸ mem_insert_self x D₂)
    · exact heq
  have hx_not_img : {x} ∉ H.image f := by
    intro hmem
    obtain ⟨D, hD, hDf⟩ := mem_image.mp hmem
    dsimp only [f] at hDf
    split_ifs at hDf with hCD
    · obtain ⟨y, hy⟩ := (hH.2.1 D hD).1
      have := mem_singleton.mp (hDf ▸ mem_insert_of_mem hy)
      exact hnot D hD (this ▸ hy)
    · exact hnot D hD (hDf.symm ▸ mem_singleton_self x)
  have hinsC_not_img : insert x C ∉ H.image f := by
    intro hmem
    obtain ⟨D, hD, hDf⟩ := mem_image.mp hmem
    dsimp only [f] at hDf
    split_ifs at hDf with hCD
    · have hDC : D = C := by rw [← erase_insert (hnot D hD), hDf, erase_insert (hnot C hC)]
      exact hCD.2 hDC.subset
    · exact hnot D hD (hDf.symm ▸ mem_insert_self x C)
  have hx_ne_insC : ({x} : Finset α) ≠ insert x C := by
    intro h
    obtain ⟨y, hy⟩ := (hH.2.1 C hC).1
    have := mem_singleton.mp (h.symm ▸ mem_insert_of_mem hy)
    exact hnot C hC (this ▸ hy)
  -- Express the two filtered counts of `insertLeaf x H C` via `{x}`, `insert x C`, and `H.image f`.
  have hcard_f : ∀ D ∈ H, (f D).card = if C ⊂ D then D.card + 1 else D.card := by
    intro D hD; dsimp only [f]; split_ifs
    · exact card_insert_of_notMem (hnot D hD)
    · rfl
  have hcard_insC : (insert x C).card = C.card + 1 := card_insert_of_notMem (hnot C hC)
  have h2_eq : ((insertLeaf x H C).filter fun E => E.card = 2).card =
      (if C.card = 1 then 1 else 0) +
      (H.filter fun D => D.card = 2 ∧ ¬(C ⊂ D)).card := by
    unfold insertLeaf
    have hdisj : Disjoint ({insert x C} : Finset (Finset α)) (H.image f) :=
      Finset.disjoint_singleton_left.mpr hinsC_not_img
    have hfilt : (insert {x} (insert (insert x C) (H.image f))).filter (fun E => E.card = 2) =
        (if C.card = 1 then {insert x C} else ∅) ∪
        ((H.image f).filter fun E => E.card = 2) := by
      ext E
      simp only [mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | rfl | hE, hE2⟩
        · simp at hE2
        · left; rw [hcard_insC] at hE2
          rw [ite_eq_left (by omega : C.card = 1)]; exact mem_singleton_self _
        · exact Or.inr ⟨hE, hE2⟩
      · rintro (hE | ⟨hE1, hE2⟩)
        · split_ifs at hE with hC1
          · rw [mem_singleton.mp hE]; exact ⟨Or.inr (Or.inl rfl), by rw [hcard_insC, hC1]⟩
          · simp at hE
        · exact ⟨Or.inr (Or.inr hE1), hE2⟩
    rw [hfilt, card_union_of_disjoint (by
      split_ifs
      · exact Finset.disjoint_singleton_left.mpr fun h => hinsC_not_img (mem_filter.mp h).1
      · exact Finset.disjoint_empty_left _)]
    congr 1
    · split_ifs <;> simp
    · apply Finset.card_nbij' (fun E => E) (fun D => f D)
      · intro E hE
        obtain ⟨hEimg, hE2⟩ := mem_filter.mp hE
        obtain ⟨D, hD, rfl⟩ := mem_image.mp hEimg
        have hnot_ss : ¬(C ⊂ D) := by
          intro hss
          rw [hcard_f D hD, ite_eq_left hss] at hE2
          have := (hH.2.1 C hC).1.card_pos
          have := Finset.card_lt_card hss
          omega
        have hDf : f D = D := by dsimp only [f]; rw [ite_eq_right hnot_ss]
        rw [hDf] at hE2 ⊢
        exact mem_filter.mpr ⟨hD, hE2, hnot_ss⟩
      · intro D hD
        obtain ⟨hDH, hD2, hnot_ss⟩ := mem_filter.mp hD
        refine mem_filter.mpr ⟨mem_image_of_mem f hDH, ?_⟩
        rw [hcard_f D hDH, ite_eq_right hnot_ss]
        exact hD2
      · intro E hE
        obtain ⟨hEimg, hE2⟩ := mem_filter.mp hE
        obtain ⟨D, hD, rfl⟩ := mem_image.mp hEimg
        have hnot_ss : ¬(C ⊂ D) := by
          intro hss
          rw [hcard_f D hD, ite_eq_left hss] at hE2
          have := (hH.2.1 C hC).1.card_pos
          have := Finset.card_lt_card hss
          omega
        have hDf : f D = D := by dsimp only [f]; rw [ite_eq_right hnot_ss]
        simp [hDf]
      · intro D hD
        obtain ⟨_, _, hnot_ss⟩ := mem_filter.mp hD
        dsimp only [f]; rw [ite_eq_right hnot_ss]
  -- Similarly compute the count of clusters of size `S.card` in `insertLeaf x H C`.
  have htop_eq : ((insertLeaf x H C).filter fun E => E.card = S.card).card =
      (if C.card = S.card - 1 then 1 else 0) +
      (H.filter fun D => (C ⊂ D ∧ D.card = S.card - 1) ∨ (¬(C ⊂ D) ∧ D.card = S.card)).card := by
    unfold insertLeaf
    have hfilt : (insert {x} (insert (insert x C) (H.image f))).filter (fun E => E.card = S.card) =
        (if C.card = S.card - 1 then {insert x C} else ∅) ∪
        ((H.image f).filter fun E => E.card = S.card) := by
      ext E
      simp only [mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | rfl | hE, hEc⟩
        · simp at hEc; omega
        · left; rw [hcard_insC] at hEc
          rw [ite_eq_left (by omega : C.card = S.card - 1)]; exact mem_singleton_self _
        · exact Or.inr ⟨hE, hEc⟩
      · rintro (hE | ⟨hE1, hE2⟩)
        · split_ifs at hE with hCp
          · rw [mem_singleton.mp hE]
            exact ⟨Or.inr (Or.inl rfl), by rw [hcard_insC]; omega⟩
          · simp at hE
        · exact ⟨Or.inr (Or.inr hE1), hE2⟩
    rw [hfilt, card_union_of_disjoint (by
      split_ifs
      · exact Finset.disjoint_singleton_left.mpr fun h => hinsC_not_img (mem_filter.mp h).1
      · exact Finset.disjoint_empty_left _)]
    congr 1
    · split_ifs <;> simp
    · symm
      apply Finset.card_nbij (fun D => f D)
      · intro D hD
        obtain ⟨hDH, hcond⟩ := mem_filter.mp hD
        refine mem_filter.mpr ⟨mem_image_of_mem f hDH, ?_⟩
        rw [hcard_f D hDH]
        rcases hcond with ⟨hss, hDc⟩ | ⟨hnss, hDc⟩
        · rw [ite_eq_left hss]; omega
        · rw [ite_eq_right hnss]; exact hDc
      · intro D₁ hD₁ D₂ hD₂ heq
        exact hf_inj (mem_filter.mp hD₁).1 (mem_filter.mp hD₂).1 heq
      · intro E hE
        obtain ⟨hEimg, hEc⟩ := mem_filter.mp hE
        obtain ⟨D, hD, rfl⟩ := mem_image.mp hEimg
        rw [hcard_f D hD] at hEc
        refine ⟨D, mem_filter.mpr ⟨hD, ?_⟩, rfl⟩
        by_cases hss : C ⊂ D
        · rw [ite_eq_left hss] at hEc; exact Or.inl ⟨hss, by omega⟩
        · rw [ite_eq_right hss] at hEc; exact Or.inr ⟨hss, hEc⟩
  -- Helper: `(H.filter (card = S.card - 1)).card ≤ 1`, and equals 1 iff `IsRootCherry S H`.
  have hroot_card : (H.filter fun D => D.card = S.card - 1).card =
      if IsRootCherry S H then 1 else 0 := by
    by_cases hrc : IsRootCherry S H
    · rw [ite_eq_left hrc]
      obtain ⟨D₀, hD₀, hD₀c⟩ := hrc
      have heq : (H.filter fun D => D.card = S.card - 1) = {D₀} := by
        ext D; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hDH, hDc⟩; exact eq_of_card_pred hH hS hDH hD₀ hDc hD₀c
        · rintro rfl; exact ⟨hD₀, hD₀c⟩
      rw [heq]; simp
    · rw [ite_eq_right hrc]
      have hempty : (H.filter fun D => D.card = S.card - 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro D hD hDc; exact hrc ⟨D, hD, hDc⟩
      simp [hempty]
  unfold hierCherryCount
  rw [hS_ins, h2_eq, htop_eq]
  -- Now split into the 3 cases: `C = S`, `C.card = 1`, and `2 ≤ C.card ∧ C ≠ S`.
  by_cases hCS : C = S
  · rw [hCS]
    have hnot1 : S.card ≠ 1 := by omega
    have hnotp : S.card ≠ S.card - 1 := by omega
    have hnot_ss : ∀ D ∈ H, ¬(S ⊂ D) := fun D hD hss =>
      (Finset.card_lt_card hss).not_ge (card_le_card (hH.2.1 D hD).2)
    have h2' : (H.filter fun D => D.card = 2 ∧ ¬(S ⊂ D)) = H.filter (fun D => D.card = 2) := by
      ext D; simp only [mem_filter]; constructor
      · rintro ⟨hD, h2, _⟩; exact ⟨hD, h2⟩
      · rintro ⟨hD, h2⟩; exact ⟨hD, h2, hnot_ss D hD⟩
    have htop' : (H.filter fun D => (S ⊂ D ∧ D.card = S.card - 1) ∨
        (¬(S ⊂ D) ∧ D.card = S.card)) = {S} := by
      ext D; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hD, ⟨hss, _⟩ | ⟨_, hDc⟩⟩
        · exact False.elim (hnot_ss D hD hss)
        · exact Finset.eq_of_subset_of_card_le (hH.2.1 D hD).2 (by omega)
      · intro hD; rw [hD]; exact ⟨hH.1, Or.inr ⟨hnot_ss S hH.1, rfl⟩⟩
    have hinc : IncreasesCherry S H S ↔ ¬IsRootCherry S H := by
      unfold IncreasesCherry
      constructor
      · rintro (⟨_, h⟩ | ⟨b, _, hCb, _⟩)
        · exact h
        · have := congrArg Finset.card hCb; simp at this; omega
      · exact fun h => Or.inl ⟨rfl, h⟩
    rw [ite_eq_right hnot1, ite_eq_right hnotp, h2', htop', card_singleton, hroot_card]
    by_cases hrc : IsRootCherry S H
    · rw [ite_eq_left hrc, ite_eq_right (fun h => hinc.mp h hrc)]; omega
    · rw [ite_eq_right hrc, ite_eq_left (hinc.mpr hrc)]; omega
  · by_cases hC1 : C.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hC1
      have hbS : b ∈ S := (hH.2.1 {b} hC).2 (mem_singleton_self b)
      have hnotp : ({b} : Finset α).card ≠ S.card - 1 := by simp; omega
      have hinc : IncreasesCherry S H {b} ↔ ¬IsCherryLeaf S H b := by
        unfold IncreasesCherry
        constructor
        · rintro (⟨hS1, _⟩ | ⟨c, _, hbc, hnc⟩)
          · exfalso; exact hCS hS1
          · have hcb : b = c := mem_singleton.mp (hbc ▸ mem_singleton_self b)
            exact hcb ▸ hnc
        · exact fun h => Or.inr ⟨b, hbS, rfl, h⟩
      -- Compute `(H.filter (fun D => D.card = 2 ∧ ¬({b} ⊂ D))).card`.
      have h2_split : (H.filter fun D => D.card = 2).card =
          (H.filter fun D => D.card = 2 ∧ ¬({b} ⊂ D)).card +
          (if ∃ D ∈ H, D.card = 2 ∧ b ∈ D then 1 else 0) := by
        have hpart : (H.filter fun D => D.card = 2).card =
            ((H.filter fun D => D.card = 2).filter fun D => ¬({b} ⊂ D)).card +
            ((H.filter fun D => D.card = 2).filter fun D => {b} ⊂ D).card := by
          rw [add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm
        have hA : ((H.filter fun D => D.card = 2).filter fun D => ¬({b} ⊂ D)) =
            H.filter fun D => D.card = 2 ∧ ¬({b} ⊂ D) := by
          ext D; simp [and_assoc]
        have hB : ((H.filter fun D => D.card = 2).filter fun D => {b} ⊂ D).card =
            if ∃ D ∈ H, D.card = 2 ∧ b ∈ D then 1 else 0 := by
          by_cases hex : ∃ D ∈ H, D.card = 2 ∧ b ∈ D
          · rw [ite_eq_left hex]
            obtain ⟨D₀, hD₀, hD₀2, hbD₀⟩ := hex
            have heq : ((H.filter fun D => D.card = 2).filter fun D => {b} ⊂ D) = {D₀} := by
              ext D; simp only [mem_filter, mem_singleton]
              constructor
              · rintro ⟨⟨hD, hD2⟩, hss⟩
                by_contra hne
                exact Finset.disjoint_left.mp (disjoint_of_card_two hH hD hD₀ hD2 hD₀2 hne)
                  (hss.1 (mem_singleton_self b)) hbD₀
              · rintro rfl
                refine ⟨⟨hD₀, hD₀2⟩, Finset.ssubset_iff_subset_ne.mpr
                  ⟨singleton_subset_iff.mpr hbD₀, fun h => by
                    have := congrArg Finset.card h; simp at this; omega⟩⟩
            rw [heq]; simp
          · rw [ite_eq_right hex]
            have hempty : ((H.filter fun D => D.card = 2).filter fun D => {b} ⊂ D) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro D hD hss
              obtain ⟨hDH, hD2⟩ := mem_filter.mp hD
              exact hex ⟨D, hDH, hD2, hss.1 (mem_singleton_self b)⟩
            simp [hempty]
        rw [hpart, hA, hB]
      -- Compute the `S.card` filter in `htop_eq`.
      have htop_b : (H.filter fun D => ({b} ⊂ D ∧ D.card = S.card - 1) ∨
          (¬({b} ⊂ D) ∧ D.card = S.card)).card =
          (H.filter fun D => D.card = S.card - 1).card - (if S.erase b ∈ H then 1 else 0) := by
        have hnotS : ∀ D ∈ H, D.card = S.card → {b} ⊂ D := by
          intro D hD hDc
          have hDS : D = S := Finset.eq_of_subset_of_card_le (hH.2.1 D hD).2 (by omega)
          rw [hDS]
          exact Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hbS, fun h => by
            have := congrArg Finset.card h; simp at this; omega⟩
        have hfilt_eq : (H.filter fun D => ({b} ⊂ D ∧ D.card = S.card - 1) ∨
            (¬({b} ⊂ D) ∧ D.card = S.card)) =
            (H.filter fun D => D.card = S.card - 1 ∧ b ∈ D) := by
          ext D; simp only [mem_filter]
          constructor
          · rintro ⟨hD, ⟨hss, hDc⟩ | ⟨hnss, hDc⟩⟩
            · exact ⟨hD, hDc, hss.1 (mem_singleton_self b)⟩
            · exact False.elim (hnss (hnotS D hD hDc))
          · rintro ⟨hD, hDc, hbD⟩
            refine ⟨hD, Or.inl ⟨Finset.ssubset_iff_subset_ne.mpr
              ⟨singleton_subset_iff.mpr hbD, fun h => by
                have := congrArg Finset.card h; simp at this; omega⟩, hDc⟩⟩
        rw [hfilt_eq]
        by_cases hrc : IsRootCherry S H
        · obtain ⟨D₀, hD₀, hD₀c⟩ := hrc
          obtain ⟨c, hcS, rfl⟩ := exists_erase_of_card_pred hH hD₀ hD₀c (by omega)
          have hroot_eq : (H.filter fun D => D.card = S.card - 1) = {S.erase c} := by
            ext D; simp only [mem_filter, mem_singleton]
            exact ⟨fun ⟨hD, hDc⟩ => eq_of_card_pred hH hS hD hD₀ hDc hD₀c,
              fun h => h ▸ ⟨hD₀, hD₀c⟩⟩
          by_cases hcb : c = b
          · subst hcb
            have hempty : (H.filter fun D => D.card = S.card - 1 ∧ c ∈ D) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro D hD ⟨hDc, hcD⟩
              have hDeq := eq_of_card_pred hH hS hD hD₀ hDc hD₀c
              exact (mem_erase.mp (hDeq ▸ hcD)).1 rfl
            rw [hempty, hroot_eq, ite_eq_left hD₀]; simp
          · have hnb : S.erase b ∉ H := fun her => by
              have heq := eq_of_card_pred hH hS her hD₀ (card_erase_of_mem hbS) hD₀c
              have hc : c ∈ S.erase b := mem_erase.mpr ⟨hcb, hcS⟩
              rw [heq] at hc
              exact (mem_erase.mp hc).1 rfl
            have hmem : (H.filter fun D => D.card = S.card - 1 ∧ b ∈ D) = {S.erase c} := by
              ext D; simp only [mem_filter, mem_singleton]
              constructor
              · rintro ⟨hD, hDc, _⟩; exact eq_of_card_pred hH hS hD hD₀ hDc hD₀c
              · rintro rfl; exact ⟨hD₀, hD₀c, mem_erase.mpr ⟨Ne.symm hcb, hbS⟩⟩
            rw [hmem, hroot_eq, ite_eq_right hnb]; simp
        · have hnb : S.erase b ∉ H := fun her => hrc ⟨S.erase b, her, card_erase_of_mem hbS⟩
          have hempty1 : (H.filter fun D => D.card = S.card - 1 ∧ b ∈ D) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro D hD ⟨hDc, _⟩; exact hrc ⟨D, hD, hDc⟩
          have hempty2 : (H.filter fun D => D.card = S.card - 1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro D hD hDc; exact hrc ⟨D, hD, hDc⟩
          rw [hempty1, hempty2, ite_eq_right hnb]; simp
      rw [ite_eq_left (card_singleton b), ite_eq_right hnotp, htop_b]
      by_cases her : S.erase b ∈ H
      · have hno2 : ¬∃ D ∈ H, D.card = 2 ∧ b ∈ D := by
          rintro ⟨D, hD, hD2, hbD⟩
          exact not_mem_card_two_of_erase_mem hH hS hbS her hD hD2 hbD
        have hcl : IsCherryLeaf S H b := Or.inr her
        have hroot1 : 1 ≤ (H.filter fun D => D.card = S.card - 1).card := by
          rw [hroot_card, ite_eq_left ⟨S.erase b, her, card_erase_of_mem hbS⟩]
        rw [ite_eq_right hno2, add_zero] at h2_split
        rw [ite_eq_left her, ite_eq_right (fun h => hinc.mp h hcl)]
        omega
      · rw [ite_eq_right her, Nat.sub_zero]
        by_cases h2ex : ∃ D ∈ H, D.card = 2 ∧ b ∈ D
        · have hcl : IsCherryLeaf S H b := Or.inl h2ex
          rw [ite_eq_left h2ex] at h2_split
          rw [ite_eq_right (fun h => hinc.mp h hcl)]
          omega
        · have hcl : ¬IsCherryLeaf S H b := by
            rintro (h | h)
            · exact h2ex h
            · exact her h
          rw [ite_eq_right h2ex, add_zero] at h2_split
          rw [ite_eq_left (hinc.mpr hcl)]
          omega
    · -- Case `2 ≤ C.card ∧ C ≠ S`: count is unchanged.
      have hCge2 : 2 ≤ C.card := by have := (hH.2.1 C hC).1.card_pos; omega
      have hnot_inc : ¬IncreasesCherry S H C := by
        rintro (⟨h1, _⟩ | ⟨b, _, h2, _⟩)
        · exact hCS h1
        · have := congrArg Finset.card h2; simp at this; omega
      have h2' : (H.filter fun D => D.card = 2 ∧ ¬(C ⊂ D)) = H.filter (fun D => D.card = 2) := by
        ext D; simp only [mem_filter]
        refine ⟨fun ⟨hD, h2, _⟩ => ⟨hD, h2⟩, fun ⟨hD, h2⟩ => ⟨hD, h2, fun hss => ?_⟩⟩
        have := Finset.card_lt_card hss; omega
      have hCS_ss : C ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨(hH.2.1 C hC).2, hCS⟩
      have htop_eq' : (if C.card = S.card - 1 then 1 else 0) +
          (H.filter fun D => (C ⊂ D ∧ D.card = S.card - 1) ∨
            (¬(C ⊂ D) ∧ D.card = S.card)).card =
          (H.filter fun D => D.card = S.card - 1).card := by
        have hnotS : ∀ D ∈ H, D.card = S.card → C ⊂ D := fun D hD hDc => by
          have : D = S := Finset.eq_of_subset_of_card_le (hH.2.1 D hD).2 (by omega)
          exact this ▸ hCS_ss
        by_cases hCp : C.card = S.card - 1
        · rw [ite_eq_left hCp, hroot_card, ite_eq_left ⟨C, hC, hCp⟩]
          have hempty : (H.filter fun D => (C ⊂ D ∧ D.card = S.card - 1) ∨
              (¬(C ⊂ D) ∧ D.card = S.card)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro D hD hcond
            rcases hcond with ⟨hss, hDc⟩ | ⟨hnss, hDc⟩
            · have := Finset.card_lt_card hss; omega
            · exact hnss (hnotS D hD hDc)
          simp [hempty]
        · rw [ite_eq_right hCp, zero_add]
          congr 1; ext D; simp only [mem_filter]
          constructor
          · rintro ⟨hD, ⟨_, hDc⟩ | ⟨hnss, hDc⟩⟩
            · exact ⟨hD, hDc⟩
            · exact False.elim (hnss (hnotS D hD hDc))
          · rintro ⟨hD, hDc⟩
            refine ⟨hD, Or.inl ⟨?_, hDc⟩⟩
            rcases hH.2.2.2.1 C hC D hD with h | h | h
            · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, fun he => hCp (he ▸ hDc)⟩
            · exfalso
              have := card_le_card h
              have hle := card_le_card (hH.2.1 C hC).2
              have hne : C.card ≠ S.card := fun he =>
                hCS (Finset.eq_of_subset_of_card_le (hH.2.1 C hC).2 (by omega))
              omega
            · exfalso
              have hsub : C ∪ D ⊆ S := Finset.union_subset (hH.2.1 C hC).2 (hH.2.1 D hD).2
              have := card_le_card hsub
              rw [card_union_of_disjoint h] at this
              omega
      rw [ite_eq_right hC1, zero_add, h2', htop_eq', ite_eq_right hnot_inc, add_zero]

open Classical in
/-- Number of clusters `C ∈ H` where inserting a new leaf increases `hierCherryCount` by `1`
is `(S.card + 1) - 2 * hierCherryCount S H`. -/
private theorem card_increasesCherry {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    2 * hierCherryCount S H ≤ S.card + 1 ∧
    (H.filter (IncreasesCherry S H)).card = S.card + 1 - 2 * hierCherryCount S H := by
  -- Count `b ∈ S` with `IsCherryLeaf S H b`.
  let L2 := S.filter fun b => ∃ C ∈ H, C.card = 2 ∧ b ∈ C
  let Lr := S.filter fun b => S.erase b ∈ H
  have hL2_card : L2.card = 2 * (H.filter fun C => C.card = 2).card := by
    have hbi : L2 = (H.filter fun C => C.card = 2).biUnion (fun C => C) := by
      ext b; simp only [L2, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨_, C, hC, hC2, hbC⟩; exact ⟨C, ⟨hC, hC2⟩, hbC⟩
      · rintro ⟨C, ⟨hC, hC2⟩, hbC⟩; exact ⟨(hH.2.1 C hC).2 hbC, C, hC, hC2, hbC⟩
    rw [hbi, card_biUnion (fun C hC D hD hne =>
      disjoint_of_card_two hH (mem_filter.mp hC).1 (mem_filter.mp hD).1
        (mem_filter.mp hC).2 (mem_filter.mp hD).2 hne)]
    calc ∑ C ∈ H.filter (fun C => C.card = 2), C.card
        = ∑ _C ∈ H.filter (fun C => C.card = 2), 2 :=
          sum_congr rfl fun C hC => (mem_filter.mp hC).2
      _ = 2 * (H.filter fun C => C.card = 2).card := by simp [mul_comm]
  have hLr_card : Lr.card = (H.filter fun C => C.card = S.card - 1).card := by
    apply card_nbij (fun b => S.erase b)
    · intro b hb
      obtain ⟨hbS, her⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨her, card_erase_of_mem hbS⟩
    · intro b₁ hb₁ b₂ hb₂ heq
      dsimp at heq
      have h1 := (mem_filter.mp hb₁).1
      have h2 := (mem_filter.mp hb₂).1
      by_contra hne
      have : b₁ ∈ S.erase b₂ := mem_erase.mpr ⟨hne, h1⟩
      rw [← heq] at this
      exact (mem_erase.mp this).1 rfl
    · intro C hC
      obtain ⟨hCH, hCc⟩ := mem_filter.mp hC
      obtain ⟨b, hbS, rfl⟩ := exists_erase_of_card_pred hH hCH hCc (by omega)
      exact ⟨b, mem_filter.mpr ⟨hbS, hCH⟩, rfl⟩
  have hdisj_L : Disjoint L2 Lr := by
    rw [Finset.disjoint_left]
    intro b hb2 hbr
    obtain ⟨_, C, hC, hC2, hbC⟩ := mem_filter.mp hb2
    obtain ⟨hbS, her⟩ := mem_filter.mp hbr
    exact not_mem_card_two_of_erase_mem hH hS hbS her hC hC2 hbC
  have hCL_eq : S.filter (IsCherryLeaf S H) = L2 ∪ Lr := by
    ext b; simp [L2, Lr, IsCherryLeaf, and_or_left]
  have hCL_card : (S.filter (IsCherryLeaf S H)).card =
      2 * (H.filter fun C => C.card = 2).card + (H.filter fun C => C.card = S.card - 1).card := by
    rw [hCL_eq, card_union_of_disjoint hdisj_L, hL2_card, hLr_card]
  have hCL_le : (S.filter (IsCherryLeaf S H)).card ≤ S.card := card_le_card (filter_subset _ _)
  have hroot_le1 : (H.filter fun C => C.card = S.card - 1).card ≤ 1 := by
    by_cases hrc : IsRootCherry S H
    · obtain ⟨D₀, hD₀, hD₀c⟩ := hrc
      have heq : (H.filter fun C => C.card = S.card - 1) = {D₀} := by
        ext D; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hD, hDc⟩ => eq_of_card_pred hH hS hD hD₀ hDc hD₀c, fun h => h ▸ ⟨hD₀, hD₀c⟩⟩
      rw [heq]; simp
    · have hempty : (H.filter fun C => C.card = S.card - 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro D hD hDc; exact hrc ⟨D, hD, hDc⟩
      rw [hempty]; simp
  have h2k_le : 2 * hierCherryCount S H ≤ S.card + 1 := by
    unfold hierCherryCount; omega
  refine ⟨h2k_le, ?_⟩
  -- Split `H.filter (IncreasesCherry S H)` into `{S}` (if `¬IsRootCherry`) and singletons.
  let incR := if IsRootCherry S H then (∅ : Finset (Finset α)) else {S}
  let incL := (S.filter fun b => ¬IsCherryLeaf S H b).image (fun b => ({b} : Finset α))
  have hinc_eq : H.filter (IncreasesCherry S H) = incR ∪ incL := by
    ext C
    simp only [mem_filter, mem_union, incR, incL, mem_image, IncreasesCherry]
    constructor
    · rintro ⟨_, ⟨rfl, hnrc⟩ | ⟨b, hbS, rfl, hncl⟩⟩
      · left; rw [ite_eq_right hnrc]; exact mem_singleton_self _
      · right; exact ⟨b, ⟨hbS, hncl⟩, rfl⟩
    · rintro (h | ⟨b, ⟨hbS, hncl⟩, rfl⟩)
      · by_cases hrc : IsRootCherry S H
        · rw [ite_eq_left hrc] at h; simp at h
        · rw [ite_eq_right hrc, mem_singleton] at h; subst h
          exact ⟨hH.1, Or.inl ⟨rfl, hrc⟩⟩
      · exact ⟨hH.2.2.1 b hbS, Or.inr ⟨b, hbS, rfl, hncl⟩⟩
  have hdisj_inc : Disjoint incR incL := by
    rw [Finset.disjoint_left]
    intro C hR hL
    obtain ⟨b, _, rfl⟩ := mem_image.mp hL
    dsimp only [incR] at hR
    split_ifs at hR
    · simp at hR
    · rw [mem_singleton] at hR
      have := congrArg Finset.card hR; simp at this; omega
  have hincR_card : incR.card = 1 - (H.filter fun C => C.card = S.card - 1).card := by
    dsimp only [incR]
    by_cases hrc : IsRootCherry S H
    · rw [ite_eq_left hrc]
      obtain ⟨D₀, hD₀, hD₀c⟩ := hrc
      have hpos : 1 ≤ (H.filter fun C => C.card = S.card - 1).card :=
        card_pos.mpr ⟨D₀, mem_filter.mpr ⟨hD₀, hD₀c⟩⟩
      simp; omega
    · have hempty : (H.filter fun C => C.card = S.card - 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro D hD hDc; exact hrc ⟨D, hD, hDc⟩
      rw [ite_eq_right hrc, hempty]; simp
  have hincL_card : incL.card = S.card - (S.filter (IsCherryLeaf S H)).card := by
    dsimp only [incL]
    rw [card_image_of_injective _ (fun a b h => Finset.singleton_injective h)]
    have := Finset.card_filter_add_card_filter_not (s := S) (p := IsCherryLeaf S H)
    omega
  rw [hinc_eq, card_union_of_disjoint hdisj_inc, hincR_card, hincL_card, hCL_card]
  unfold hierCherryCount
  omega

/-- Every binary hierarchy on `S` with `|S| ≥ 3` has `hierCherryCount S H ≥ 2`. -/
private theorem two_le_hierCherryCount {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    2 ≤ hierCherryCount S H := by
  -- Every binary hierarchy on `|S| ≥ 2` contains a cluster of size `2`.
  have hex2 : ∀ (T : Finset α) (K : Finset (Finset α)),
      IsBinaryHierarchy T K → 2 ≤ T.card → ∃ C ∈ K, C.card = 2 := by
    intro T K hK hT2
    induction hm : T.card using Nat.strong_induction_on generalizing T K with
    | _ m ih =>
      by_cases hm2 : m = 2
      · exact ⟨T, hK.1, hm.trans hm2⟩
      · obtain ⟨D₁, hD₁, D₂, hD₂, hdisj, hunion⟩ := hK.2.2.2.2 T hK.1 (by omega)
        have hadd : D₁.card + D₂.card = m := by rw [← card_union_of_disjoint hdisj, hunion, hm]
        have hpos1 := (hK.2.1 D₁ hD₁).1.card_pos
        have hpos2 := (hK.2.1 D₂ hD₂).1.card_pos
        by_cases h1 : 2 ≤ D₁.card
        · obtain ⟨C, hC, hC2⟩ := ih D₁.card (by omega) D₁ (K.filter (· ⊆ D₁))
            (isBinaryHierarchy_filter hK hD₁) h1 rfl
          exact ⟨C, (mem_filter.mp hC).1, hC2⟩
        · have h2 : 2 ≤ D₂.card := by omega
          obtain ⟨C, hC, hC2⟩ := ih D₂.card (by omega) D₂ (K.filter (· ⊆ D₂))
            (isBinaryHierarchy_filter hK hD₂) h2 rfl
          exact ⟨C, (mem_filter.mp hC).1, hC2⟩
  obtain ⟨D₁, hD₁, D₂, hD₂, hdisj, hunion⟩ := hH.2.2.2.2 S hH.1 (by omega)
  have hadd : D₁.card + D₂.card = S.card := by rw [← card_union_of_disjoint hdisj, hunion]
  have hpos1 := (hH.2.1 D₁ hD₁).1.card_pos
  have hpos2 := (hH.2.1 D₂ hD₂).1.card_pos
  unfold hierCherryCount
  by_cases h1 : D₁.card = 1
  · have hD2c : D₂.card = S.card - 1 := by omega
    obtain ⟨C, hC, hC2⟩ := hex2 D₂ (H.filter (· ⊆ D₂)) (isBinaryHierarchy_filter hH hD₂) (by omega)
    have h1' : 1 ≤ (H.filter fun C => C.card = 2).card :=
      card_pos.mpr ⟨C, mem_filter.mpr ⟨(mem_filter.mp hC).1, hC2⟩⟩
    have h2' : 1 ≤ (H.filter fun C => C.card = S.card - 1).card :=
      card_pos.mpr ⟨D₂, mem_filter.mpr ⟨hD₂, hD2c⟩⟩
    omega
  · by_cases h2 : D₂.card = 1
    · have hD1c : D₁.card = S.card - 1 := by omega
      obtain ⟨C, hC, hC2⟩ :=
        hex2 D₁ (H.filter (· ⊆ D₁)) (isBinaryHierarchy_filter hH hD₁) (by omega)
      have h1' : 1 ≤ (H.filter fun C => C.card = 2).card :=
        card_pos.mpr ⟨C, mem_filter.mpr ⟨(mem_filter.mp hC).1, hC2⟩⟩
      have h2' : 1 ≤ (H.filter fun C => C.card = S.card - 1).card :=
        card_pos.mpr ⟨D₁, mem_filter.mpr ⟨hD₁, hD1c⟩⟩
      omega
    · obtain ⟨C₁, hC₁, hC₁2⟩ :=
        hex2 D₁ (H.filter (· ⊆ D₁)) (isBinaryHierarchy_filter hH hD₁) (by omega)
      obtain ⟨C₂, hC₂, hC₂2⟩ :=
        hex2 D₂ (H.filter (· ⊆ D₂)) (isBinaryHierarchy_filter hH hD₂) (by omega)
      have hne : C₁ ≠ C₂ := by
        intro heq; subst heq
        obtain ⟨y, hy⟩ := (hH.2.1 C₁ (mem_filter.mp hC₁).1).1
        exact Finset.disjoint_left.mp hdisj ((mem_filter.mp hC₁).2 hy) ((mem_filter.mp hC₂).2 hy)
      have hsub : ({C₁, C₂} : Finset (Finset α)) ⊆ H.filter (fun C => C.card = 2) := by
        intro C hC
        rcases mem_insert.mp hC with rfl | hC
        · exact mem_filter.mpr ⟨(mem_filter.mp hC₁).1, hC₁2⟩
        · rw [mem_singleton.mp hC]; exact mem_filter.mpr ⟨(mem_filter.mp hC₂).1, hC₂2⟩
      have := card_le_card hsub
      rw [card_pair hne] at this
      omega

/-- The number of unrooted binary phylogenetic trees on `Fin n` with exactly `k` cherries. -/
private noncomputable def cherryNum (n k : ℕ) : ℕ :=
  Nat.card (classesWith n (· = k))

/-- Express `cherryNum n k` in terms of binary hierarchies on `S` of cardinality `n - 1`. -/
private theorem cherryNum_eq_card_hier {α : Type*} [DecidableEq α] {S : Finset α} {n k : ℕ}
    (hn : 4 ≤ n) (hSc : S.card = n - 1) :
    cherryNum n k = Nat.card {H : Finset (Finset α) //
      IsBinaryHierarchy S H ∧ hierCherryCount S H = k} := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let S0 : Finset (Fin n) := Finset.univ.erase a
  have hS0c : S0.card = n - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  -- Transport along `quotEquivHierarchy a` and a bijection `S0 ≃ S`.
  have h1 : cherryNum n k = Nat.card {H : Finset (Finset (Fin n)) //
      IsBinaryHierarchy S0 H ∧ hierCherryCount S0 H = k} := by
    unfold cherryNum
    rw [classesWith_eq]
    have hiff (q : Quot (UnrootedBinaryTree.Iso (X := Fin n))) :
        (q ∈ {q : TreeClass n | classCherryCount n q = k}) ↔
        hierCherryCount S0 (quotEquivHierarchy a q).1 = k := by
      simp only [Set.mem_ofPred_eq]
      rw [classCherryCount_eq_hierCherryCount hn a q]
    let e := (Equiv.subtypeEquiv
      (p := fun q : TreeClass n => q ∈ {q : TreeClass n | classCherryCount n q = k})
      (q := fun H => hierCherryCount S0 H.1 = k)
      (quotEquivHierarchy a) hiff).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (IsBinaryHierarchy S0)
        (fun H => hierCherryCount S0 H = k))
    exact Nat.card_congr e
  rw [h1]
  have hcard_eq : Fintype.card {x // x ∈ S0} = Fintype.card {x // x ∈ S} := by
    simp [hS0c, hSc]
  let eS : {x // x ∈ S0} ≃ {x // x ∈ S} := Fintype.equivOfCardEq hcard_eq
  -- Transport clusters along `eS : S0 ≃ S`.
  let mapC (C : Finset (Fin n)) : Finset α :=
    (S0.attach.filter fun x => x.1 ∈ C).image (fun x => (eS x).1)
  let unmapC (D : Finset α) : Finset (Fin n) :=
    (S.attach.filter fun y => y.1 ∈ D).image (fun y => (eS.symm y).1)
  have hmap_unmap : ∀ C ⊆ S0, unmapC (mapC C) = C := by
    intro C hC
    ext x
    simp only [unmapC, mapC, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨y, hy, ⟨z, hz, hzC, hzy⟩, rfl⟩
      have h1 : (⟨y, hy⟩ : {y // y ∈ S}) = eS ⟨z, hz⟩ := Subtype.ext hzy.symm
      rw [h1, eS.symm_apply_apply]; exact hzC
    · intro hxC
      refine ⟨(eS ⟨x, hC hxC⟩).1, (eS ⟨x, hC hxC⟩).2, ⟨x, hC hxC, hxC, rfl⟩, ?_⟩
      simp
  have hunmap_map : ∀ D ⊆ S, mapC (unmapC D) = D := by
    intro D hD
    ext y
    simp only [unmapC, mapC, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, ⟨z, hz, hzD, hzx⟩, rfl⟩
      have h1 : (⟨x, hx⟩ : {x // x ∈ S0}) = eS.symm ⟨z, hz⟩ := Subtype.ext hzx.symm
      rw [h1, eS.apply_symm_apply]; exact hzD
    · intro hyD
      refine ⟨(eS.symm ⟨y, hD hyD⟩).1, (eS.symm ⟨y, hD hyD⟩).2, ⟨y, hD hyD, hyD, rfl⟩, ?_⟩
      simp
  have hmap_card : ∀ C ⊆ S0, (mapC C).card = C.card := by
    intro C hC
    dsimp only [mapC]
    rw [card_image_of_injective _ (fun x y h => eS.injective (Subtype.ext h))]
    apply card_nbij (fun x : {x // x ∈ S0} => x.1)
    · intro x hx; exact (mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro x hx; exact ⟨⟨x, hC hx⟩, mem_filter.mpr ⟨mem_attach _ _, hx⟩, rfl⟩
  have hunmap_card : ∀ D ⊆ S, (unmapC D).card = D.card := by
    intro D hD
    dsimp only [unmapC]
    rw [card_image_of_injective _ (fun x y h => eS.symm.injective (Subtype.ext h))]
    apply card_nbij (fun y : {y // y ∈ S} => y.1)
    · intro y hy; exact (mem_filter.mp hy).2
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro y hy; exact ⟨⟨y, hD hy⟩, mem_filter.mpr ⟨mem_attach _ _, hy⟩, rfl⟩
  have hmap_S0 : mapC S0 = S := by
    ext y; simp only [mapC, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, _, rfl⟩; exact (eS ⟨x, hx⟩).2
    · intro hy; exact ⟨(eS.symm ⟨y, hy⟩).1, (eS.symm ⟨y, hy⟩).2, (eS.symm ⟨y, hy⟩).2, by simp⟩
  have hunmap_S : unmapC S = S0 := by
    rw [← hmap_S0, hmap_unmap S0 Subset.rfl]
  have hmap_sub : ∀ {C₁ C₂ : Finset (Fin n)}, C₁ ⊆ S0 → C₂ ⊆ S0 →
      (mapC C₁ ⊆ mapC C₂ ↔ C₁ ⊆ C₂) := by
    intro C₁ C₂ h1 h2
    constructor
    · intro h x hx
      have hx' : (eS ⟨x, h1 hx⟩).1 ∈ mapC C₂ := h (mem_image.mpr ⟨⟨x, h1 hx⟩,
        mem_filter.mpr ⟨mem_attach _ _, hx⟩, rfl⟩)
      obtain ⟨z, hz, hzeq⟩ := mem_image.mp hx'
      have hz_eq : z = ⟨x, h1 hx⟩ := eS.injective (Subtype.ext hzeq)
      have hzC := (mem_filter.mp hz).2
      rwa [hz_eq] at hzC
    · intro h y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_attach _ _, h (mem_filter.mp hz).2⟩, rfl⟩
  have hmap_disj : ∀ {C₁ C₂ : Finset (Fin n)}, C₁ ⊆ S0 → C₂ ⊆ S0 →
      (Disjoint (mapC C₁) (mapC C₂) ↔ Disjoint C₁ C₂) := by
    intro C₁ C₂ h1 h2
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro hd x hx1 hx2
      exact hd (mem_image.mpr ⟨⟨x, h1 hx1⟩, mem_filter.mpr ⟨mem_attach _ _, hx1⟩, rfl⟩)
        (mem_image.mpr ⟨⟨x, h2 hx2⟩, mem_filter.mpr ⟨mem_attach _ _, hx2⟩, rfl⟩)
    · intro hd y hy1 hy2
      obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp hy1
      obtain ⟨z₂, hz₂, heq⟩ := mem_image.mp hy2
      have : z₂ = z₁ := eS.injective (Subtype.ext heq)
      exact hd (mem_filter.mp hz₁).2 (this ▸ (mem_filter.mp hz₂).2)
  have hmap_union : ∀ C₁ C₂ : Finset (Fin n), mapC (C₁ ∪ C₂) = mapC C₁ ∪ mapC C₂ := by
    intro C₁ C₂; ext y; simp only [mapC, mem_image, mem_filter, mem_attach, true_and, mem_union]
    constructor
    · rintro ⟨x, h1 | h2, rfl⟩
      · exact Or.inl ⟨x, h1, rfl⟩
      · exact Or.inr ⟨x, h2, rfl⟩
    · rintro (⟨x, h1, rfl⟩ | ⟨x, h2, rfl⟩)
      · exact ⟨x, Or.inl h1, rfl⟩
      · exact ⟨x, Or.inr h2, rfl⟩
  have hmap_valid : ∀ H : Finset (Finset (Fin n)), IsBinaryHierarchy S0 H →
      IsBinaryHierarchy S (H.image mapC) := by
    intro H hH
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hmap_S0]; exact mem_image_of_mem mapC hH.1
    · intro D hD
      obtain ⟨C, hCH, rfl⟩ := mem_image.mp hD
      obtain ⟨hne, hsub⟩ := hH.2.1 C hCH
      refine ⟨Finset.card_pos.mp (by rw [hmap_card C hsub]; exact hne.card_pos), ?_⟩
      rw [← hmap_S0]; exact (hmap_sub hsub Subset.rfl).mpr hsub
    · intro y hy
      have hx := (eS.symm ⟨y, hy⟩).2
      refine mem_image.mpr ⟨{(eS.symm ⟨y, hy⟩).1}, hH.2.2.1 _ hx, ?_⟩
      ext z; simp only [mapC, mem_image, mem_filter, mem_attach, true_and, mem_singleton]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have : w = eS.symm ⟨y, hy⟩ := Subtype.ext hw
        rw [this, eS.apply_symm_apply]
      · rintro rfl; exact ⟨eS.symm ⟨z, hy⟩, rfl, by simp⟩
    · intro D₁ hD₁ D₂ hD₂
      obtain ⟨C₁, hC₁, rfl⟩ := mem_image.mp hD₁
      obtain ⟨C₂, hC₂, rfl⟩ := mem_image.mp hD₂
      have hs1 := (hH.2.1 C₁ hC₁).2; have hs2 := (hH.2.1 C₂ hC₂).2
      rcases hH.2.2.2.1 C₁ hC₁ C₂ hC₂ with h | h | h
      · exact Or.inl ((hmap_sub hs1 hs2).mpr h)
      · exact Or.inr (Or.inl ((hmap_sub hs2 hs1).mpr h))
      · exact Or.inr (Or.inr ((hmap_disj hs1 hs2).mpr h))
    · intro D hD hDgt
      obtain ⟨C, hCH, rfl⟩ := mem_image.mp hD
      have hsC := (hH.2.1 C hCH).2
      rw [hmap_card C hsC] at hDgt
      obtain ⟨C₁, hC₁, C₂, hC₂, hdisj, hunion⟩ := hH.2.2.2.2 C hCH hDgt
      exact ⟨mapC C₁, mem_image_of_mem mapC hC₁, mapC C₂, mem_image_of_mem mapC hC₂,
        (hmap_disj (hH.2.1 C₁ hC₁).2 (hH.2.1 C₂ hC₂).2).mpr hdisj,
        by rw [← hmap_union, hunion]⟩
  have hunmap_valid : ∀ K : Finset (Finset α), IsBinaryHierarchy S K →
      IsBinaryHierarchy S0 (K.image unmapC) := by
    intro K hK
    have hunmap_sub : ∀ {D₁ D₂ : Finset α}, D₁ ⊆ S → D₂ ⊆ S →
        (unmapC D₁ ⊆ unmapC D₂ ↔ D₁ ⊆ D₂) := by
      intro D₁ D₂ h1 h2
      have h1' : unmapC D₁ ⊆ S0 := by
        intro x hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact (eS.symm z).2
      have h2' : unmapC D₂ ⊆ S0 := by
        intro x hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact (eS.symm z).2
      rw [← hmap_sub h1' h2', hunmap_map D₁ h1, hunmap_map D₂ h2]
    have hunmap_disj : ∀ {D₁ D₂ : Finset α}, D₁ ⊆ S → D₂ ⊆ S →
        (Disjoint (unmapC D₁) (unmapC D₂) ↔ Disjoint D₁ D₂) := by
      intro D₁ D₂ h1 h2
      have h1' : unmapC D₁ ⊆ S0 := by
        intro x hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact (eS.symm z).2
      have h2' : unmapC D₂ ⊆ S0 := by
        intro x hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact (eS.symm z).2
      rw [← hmap_disj h1' h2', hunmap_map D₁ h1, hunmap_map D₂ h2]
    have hunmap_union : ∀ D₁ D₂ : Finset α, unmapC (D₁ ∪ D₂) = unmapC D₁ ∪ unmapC D₂ := by
      intro D₁ D₂; ext x; simp only [unmapC, mem_image, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · rintro ⟨y, h1 | h2, rfl⟩
        · exact Or.inl ⟨y, h1, rfl⟩
        · exact Or.inr ⟨y, h2, rfl⟩
      · rintro (⟨y, h1, rfl⟩ | ⟨y, h2, rfl⟩)
        · exact ⟨y, Or.inl h1, rfl⟩
        · exact ⟨y, Or.inr h2, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hunmap_S]; exact mem_image_of_mem unmapC hK.1
    · intro C hC
      obtain ⟨D, hDK, rfl⟩ := mem_image.mp hC
      obtain ⟨hne, hsub⟩ := hK.2.1 D hDK
      refine ⟨Finset.card_pos.mp (by rw [hunmap_card D hsub]; exact hne.card_pos), ?_⟩
      rw [← hunmap_S]; exact (hunmap_sub hsub Subset.rfl).mpr hsub
    · intro x hx
      have hy := (eS ⟨x, hx⟩).2
      refine mem_image.mpr ⟨{(eS ⟨x, hx⟩).1}, hK.2.2.1 _ hy, ?_⟩
      ext z; simp only [unmapC, mem_image, mem_filter, mem_attach, true_and, mem_singleton]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have : w = eS ⟨x, hx⟩ := Subtype.ext hw
        rw [this, eS.symm_apply_apply]
      · rintro rfl; exact ⟨eS ⟨z, hx⟩, rfl, by simp⟩
    · intro C₁ hC₁ C₂ hC₂
      obtain ⟨D₁, hD₁, rfl⟩ := mem_image.mp hC₁
      obtain ⟨D₂, hD₂, rfl⟩ := mem_image.mp hC₂
      have hs1 := (hK.2.1 D₁ hD₁).2; have hs2 := (hK.2.1 D₂ hD₂).2
      rcases hK.2.2.2.1 D₁ hD₁ D₂ hD₂ with h | h | h
      · exact Or.inl ((hunmap_sub hs1 hs2).mpr h)
      · exact Or.inr (Or.inl ((hunmap_sub hs2 hs1).mpr h))
      · exact Or.inr (Or.inr ((hunmap_disj hs1 hs2).mpr h))
    · intro C hC hCgt
      obtain ⟨D, hDK, rfl⟩ := mem_image.mp hC
      have hsD := (hK.2.1 D hDK).2
      rw [hunmap_card D hsD] at hCgt
      obtain ⟨D₁, hD₁, D₂, hD₂, hdisj, hunion⟩ := hK.2.2.2.2 D hDK hCgt
      exact ⟨unmapC D₁, mem_image_of_mem unmapC hD₁, unmapC D₂, mem_image_of_mem unmapC hD₂,
        (hunmap_disj (hK.2.1 D₁ hD₁).2 (hK.2.1 D₂ hD₂).2).mpr hdisj,
        by rw [← hunmap_union, hunion]⟩
  have hmap_hc : ∀ H : Finset (Finset (Fin n)), IsBinaryHierarchy S0 H →
      hierCherryCount S (H.image mapC) = hierCherryCount S0 H := by
    intro H hH
    have hinj : Set.InjOn mapC H := fun C₁ hC₁ C₂ hC₂ heq => by
      rw [← hmap_unmap C₁ (hH.2.1 C₁ hC₁).2, heq, hmap_unmap C₂ (hH.2.1 C₂ hC₂).2]
    unfold hierCherryCount
    rw [hSc, hS0c]
    congr 1
    · symm
      apply card_nbij mapC
      · intro C hC; obtain ⟨hCH, hC2⟩ := mem_filter.mp hC
        exact mem_filter.mpr ⟨mem_image_of_mem mapC hCH, by rw [hmap_card C (hH.2.1 C hCH).2, hC2]⟩
      · intro C₁ hC₁ C₂ hC₂ h; exact hinj (mem_filter.mp hC₁).1 (mem_filter.mp hC₂).1 h
      · intro D hD; obtain ⟨hDimg, hD2⟩ := mem_filter.mp hD
        obtain ⟨C, hCH, rfl⟩ := mem_image.mp hDimg
        exact ⟨C, mem_filter.mpr ⟨hCH, by rw [hmap_card C (hH.2.1 C hCH).2] at hD2; exact hD2⟩, rfl⟩
    · symm
      apply card_nbij mapC
      · intro C hC; obtain ⟨hCH, hCp⟩ := mem_filter.mp hC
        exact mem_filter.mpr ⟨mem_image_of_mem mapC hCH, by rw [hmap_card C (hH.2.1 C hCH).2, hCp]⟩
      · intro C₁ hC₁ C₂ hC₂ h; exact hinj (mem_filter.mp hC₁).1 (mem_filter.mp hC₂).1 h
      · intro D hD; obtain ⟨hDimg, hDp⟩ := mem_filter.mp hD
        obtain ⟨C, hCH, rfl⟩ := mem_image.mp hDimg
        exact ⟨C, mem_filter.mpr ⟨hCH, by rw [hmap_card C (hH.2.1 C hCH).2] at hDp; exact hDp⟩, rfl⟩
  apply Nat.card_congr
  refine
    { toFun := fun ⟨H, hH, hk⟩ => ⟨H.image mapC, hmap_valid H hH, by rw [hmap_hc H hH, hk]⟩
      invFun := fun ⟨K, hK, hk⟩ =>
        ⟨K.image unmapC, hunmap_valid K hK, by
          have hback : (K.image unmapC).image mapC = K := by
            ext D; simp only [mem_image]
            constructor
            · rintro ⟨_, ⟨E, hEK, rfl⟩, rfl⟩; rwa [hunmap_map E (hK.2.1 E hEK).2]
            · intro hDK; exact ⟨unmapC D, ⟨D, hDK, rfl⟩, hunmap_map D (hK.2.1 D hDK).2⟩
          rw [← hmap_hc _ (hunmap_valid K hK), hback, hk]⟩
      left_inv := fun ⟨H, hH, _⟩ => by
        apply Subtype.ext; ext C; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨E, hEH, rfl⟩, rfl⟩; rwa [hmap_unmap E (hH.2.1 E hEH).2]
        · intro hCH; exact ⟨mapC C, ⟨C, hCH, rfl⟩, hmap_unmap C (hH.2.1 C hCH).2⟩
      right_inv := fun ⟨K, hK, _⟩ => by
        apply Subtype.ext; ext D; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨E, hEK, rfl⟩, rfl⟩; rwa [hunmap_map E (hK.2.1 E hEK).2]
        · intro hDK; exact ⟨unmapC D, ⟨D, hDK, rfl⟩, hunmap_map D (hK.2.1 D hDK).2⟩ }

/-- Vanishing of `cherryNum n k` outside `2 ≤ k` and `2 * k ≤ n`. -/
private theorem cherryNum_eq_zero_of_lt {n k : ℕ} (hn : 4 ≤ n) (hk : k < 2) :
    cherryNum n k = 0 := by
  rw [cherryNum_eq_card_hier (S := Finset.range (n - 1)) hn (card_range (n - 1))]
  have : IsEmpty {H : Finset (Finset ℕ) //
      IsBinaryHierarchy (range (n - 1)) H ∧ hierCherryCount (range (n - 1)) H = k} :=
    ⟨fun ⟨_, hH, hkc⟩ => by
      have := two_le_hierCherryCount (by rw [card_range]; omega) hH
      omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

private theorem cherryNum_eq_zero_of_gt {n k : ℕ} (hn : 4 ≤ n) (hk : n < 2 * k) :
    cherryNum n k = 0 := by
  rw [cherryNum_eq_card_hier (S := Finset.range (n - 1)) hn (card_range (n - 1))]
  have : IsEmpty {H : Finset (Finset ℕ) //
      IsBinaryHierarchy (range (n - 1)) H ∧ hierCherryCount (range (n - 1)) H = k} :=
    ⟨fun ⟨_, hH, hkc⟩ => by
      have := (card_increasesCherry (by rw [card_range]; omega) hH).1
      rw [card_range] at this
      omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

/-- Base case `n = 4`: `cherryNum 4 2 = 3`. -/
private theorem cherryNum_four_two : cherryNum 4 2 = 3 := by
  classical
  let : Finite (TreeClass 4) := finite_treeClass 4 (by omega)
  let : Fintype (TreeClass 4) := Fintype.ofFinite _
  have hall : classesWith 4 (· = 2) = Set.univ := by
    ext q; simp only [classesWith_eq, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [classCherryCount_eq_hierCherryCount (by omega) (⟨0, by omega⟩ : Fin 4) q]
    have hH := (quotEquivHierarchy (⟨0, by omega⟩ : Fin 4) q).2
    have hSc : (Finset.univ.erase (⟨0, by omega⟩ : Fin 4)).card = 3 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hge := two_le_hierCherryCount (by omega) hH
    have hle := (card_increasesCherry (by omega) hH).1
    omega
  unfold cherryNum
  rw [hall, Nat.card_univ, nat_card_unrootedBinaryTree 4 (by omega)]
  decide

/-- The leaf-insertion recurrence for `cherryNum` for `n ≥ 4` and `k ≥ 1`. -/
private theorem cherryNum_succ {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) :
    cherryNum (n + 1) k =
      (n - 3 + 2 * k) * cherryNum n k + (n - 2 * (k - 1)) * cherryNum n (k - 1) := by
  classical
  let S : Finset ℕ := range (n - 1)
  let x : ℕ := n - 1
  have hSc : S.card = n - 1 := card_range (n - 1)
  have hx : x ∉ S := by simp [S, x]
  have hSins_card : (insert x S).card = n := by rw [card_insert_of_notMem hx, hSc]; omega
  rw [cherryNum_eq_card_hier (S := insert x S) (by omega) (by omega),
    cherryNum_eq_card_hier (S := S) hn hSc,
    cherryNum_eq_card_hier (S := S) hn hSc]
  -- Biject `{H' // IsBinaryHierarchy (insert x S) H' ∧ hierCherryCount (insert x S) H' = k}`
  -- with the disjoint union of stay-pairs `(H, C)` (`hc = k`, `¬IncreasesCherry`) and
  -- increase-pairs `(H, C)` (`hc = k - 1`, `IncreasesCherry`).
  let A := Σ H : {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k},
    {C : Finset ℕ // C ∈ H.1.filter (fun C => ¬IncreasesCherry S H.1 C)}
  let B := Σ H : {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k - 1},
    {C : Finset ℕ // C ∈ H.1.filter (IncreasesCherry S H.1)}
  have hbij : Nat.card {H' : Finset (Finset ℕ) //
        IsBinaryHierarchy (insert x S) H' ∧ hierCherryCount (insert x S) H' = k} =
      Nat.card (A ⊕ B) := by
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective
      (fun z : A ⊕ B => match z with
        | Sum.inl ⟨⟨H, hH, hkc⟩, ⟨C, hC⟩⟩ =>
          ⟨insertLeaf x H C, insertLeaf_valid hH hx (mem_filter.mp hC).1, by
            rw [hierCherryCount_insertLeaf (by omega) hH hx (mem_filter.mp hC).1,
              ite_eq_right (mem_filter.mp hC).2, hkc, add_zero]⟩
        | Sum.inr ⟨⟨H, hH, hkc⟩, ⟨C, hC⟩⟩ =>
          ⟨insertLeaf x H C, insertLeaf_valid hH hx (mem_filter.mp hC).1, by
            rw [hierCherryCount_insertLeaf (by omega) hH hx (mem_filter.mp hC).1,
              ite_eq_left (mem_filter.mp hC).2, hkc]; omega⟩)
      ⟨?_, ?_⟩
    · rintro (⟨⟨H₁, hH₁, h1⟩, ⟨C₁, hC₁⟩⟩ | ⟨⟨H₁, hH₁, h1⟩, ⟨C₁, hC₁⟩⟩)
        (⟨⟨H₂, hH₂, h2⟩, ⟨C₂, hC₂⟩⟩ | ⟨⟨H₂, hH₂, h2⟩, ⟨C₂, hC₂⟩⟩) heq
      · have h := congrArg Subtype.val heq
        dsimp at h
        obtain ⟨rfl, rfl⟩ := insertLeaf_injective hx hH₁ hH₂ (mem_filter.mp hC₁).1
          (mem_filter.mp hC₂).1 h
        rfl
      · have h := congrArg Subtype.val heq
        dsimp at h
        obtain ⟨rfl, rfl⟩ := insertLeaf_injective hx hH₁ hH₂ (mem_filter.mp hC₁).1
          (mem_filter.mp hC₂).1 h
        exact False.elim ((mem_filter.mp hC₁).2 (mem_filter.mp hC₂).2)
      · have h := congrArg Subtype.val heq
        dsimp at h
        obtain ⟨rfl, rfl⟩ := insertLeaf_injective hx hH₁ hH₂ (mem_filter.mp hC₁).1
          (mem_filter.mp hC₂).1 h
        exact False.elim ((mem_filter.mp hC₂).2 (mem_filter.mp hC₁).2)
      · have h := congrArg Subtype.val heq
        dsimp at h
        obtain ⟨rfl, rfl⟩ := insertLeaf_injective hx hH₁ hH₂ (mem_filter.mp hC₁).1
          (mem_filter.mp hC₂).1 h
        rfl
    · rintro ⟨H', hH', hkc'⟩
      obtain ⟨H, C, hH, hCH, rfl⟩ := insertLeaf_surjective
        (Finset.card_pos.mp (by omega)) hx hH'
      rw [hierCherryCount_insertLeaf (by omega) hH hx hCH] at hkc'
      by_cases hinc : IncreasesCherry S H C
      · rw [ite_eq_left hinc] at hkc'
        exact ⟨Sum.inr ⟨⟨H, hH, by omega⟩, ⟨C, mem_filter.mpr ⟨hCH, hinc⟩⟩⟩, rfl⟩
      · rw [ite_eq_right hinc, add_zero] at hkc'
        exact ⟨Sum.inl ⟨⟨H, hH, hkc'⟩, ⟨C, mem_filter.mpr ⟨hCH, hinc⟩⟩⟩, rfl⟩
  -- Compute `Nat.card (A ⊕ B) = Nat.card A + Nat.card B` and evaluate each fiber size.
  have hfinH : Finite {H : Finset (Finset ℕ) // IsBinaryHierarchy S H} := by
    have hsub : ∀ H : {H : Finset (Finset ℕ) // IsBinaryHierarchy S H},
        H.1 ∈ S.powerset.powerset := fun ⟨H, hH⟩ =>
      mem_powerset.mpr fun C hC => mem_powerset.mpr (hH.2.1 C hC).2
    exact Finite.of_injective (fun H => (⟨H.1, hsub H⟩ : {X // X ∈ S.powerset.powerset}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have : Finite {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k} :=
    Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : {H // IsBinaryHierarchy S H}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have : Finite {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k - 1} :=
    Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : {H // IsBinaryHierarchy S H}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  let : Fintype {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k} :=
    Fintype.ofFinite _
  let : Fintype {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k - 1} :=
    Fintype.ofFinite _
  rw [hbij, Nat.card_eq_fintype_card, Fintype.card_sum]
  dsimp only [A, B]
  rw [Fintype.card_sigma, Fintype.card_sigma,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  congr 1
  · calc ∑ H : {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k},
          Fintype.card {C : Finset ℕ // C ∈ H.1.filter (fun C => ¬IncreasesCherry S H.1 C)}
        = ∑ _H : {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k},
          (n - 3 + 2 * k) := by
            apply sum_congr rfl
            rintro ⟨H, hH, hkc⟩ _
            rw [Fintype.card_coe]
            dsimp only
            have htot := card_binaryHierarchy hH (Finset.card_pos.mp (by omega))
            have hinc := card_increasesCherry (by omega) hH
            have hpart := Finset.card_filter_add_card_filter_not (s := H) (p := IncreasesCherry S H)
            omega
      _ = (n - 3 + 2 * k) *
          Fintype.card {H : Finset (Finset ℕ) //
            IsBinaryHierarchy S H ∧ hierCherryCount S H = k} := by
            simp [mul_comm]
  · calc ∑ H : {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k - 1},
          Fintype.card {C : Finset ℕ // C ∈ H.1.filter (IncreasesCherry S H.1)}
        = ∑ _H : {H : Finset (Finset ℕ) // IsBinaryHierarchy S H ∧ hierCherryCount S H = k - 1},
          (n - 2 * (k - 1)) := by
            apply sum_congr rfl
            rintro ⟨H, hH, hkc⟩ _
            rw [Fintype.card_coe]
            dsimp only
            have hinc := card_increasesCherry (by omega) hH
            omega
      _ = (n - 2 * (k - 1)) *
          Fintype.card {H : Finset (Finset ℕ) //
            IsBinaryHierarchy S H ∧ hierCherryCount S H = k - 1} := by
            simp [mul_comm]

/-! ### Part 2: Exact PMF and variance from the recurrence -/

private theorem doubleFactorial_mul_pow_factorial (m : ℕ) :
    (2 * m) ! = 2 ^ m * m ! * (2 * m - 1)‼ := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      have h3 : 2 * (m + 2) = (2 * m + 3) + 1 := by omega
      have h4 : 2 * (m + 2) - 1 = (2 * m + 1) + 2 := by omega
      have h5 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h4, h3, Nat.factorial_succ, Nat.factorial_succ,
        show 2 * m + 2 = 2 * (m + 1) by omega, ih, h5,
        Nat.doubleFactorial_add_two, pow_succ, Nat.factorial_succ (m + 1)]
      ring

private theorem uniformProb_eq_cherryNum_div (n k : ℕ) (hn : 4 ≤ n) :
    uniformProb n (· = k) = (cherryNum n k : ℝ) / ((2 * n - 5)‼ : ℝ) := by
  unfold uniformProb cherryNum
  rw [nat_card_unrootedBinaryTree n (by omega)]

/-- Closed-form formula for `cherryNum n k` in `ℝ` (for `n ≥ 4`, `2 ≤ k`, `2 * k ≤ n`). -/
private theorem cherryNum_closed_form (n : ℕ) (hn : 4 ≤ n) :
    ∀ k : ℕ, 2 ≤ k → 2 * k ≤ n →
      (cherryNum n k : ℝ) =
        ((n ! * (n - 4)! : ℕ) : ℝ) /
          (((n - 2 * k)! * k ! * (k - 2)! * 2 ^ (2 * k - 2) : ℕ) : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro k hk hkn
    have hk2 : k = 2 := by omega
    subst hk2
    rw [cherryNum_four_two]
    norm_num
  | succ n hn ih =>
    intro k hk hkn
    have hrec := cherryNum_succ (n := n) (k := k) hn (by omega)
    have hrecR : (cherryNum (n + 1) k : ℝ) =
        ((n - 3 + 2 * k : ℕ) : ℝ) * (cherryNum n k : ℝ) +
        ((n - 2 * (k - 1) : ℕ) : ℝ) * (cherryNum n (k - 1) : ℝ) := by
      exact_mod_cast hrec
    rw [hrecR]
    -- Handle boundary cases `2 * k = n + 1` (first term is 0) and `k = 2` (second term is 0).
    have hterm1 : ((n - 3 + 2 * k : ℕ) : ℝ) * (cherryNum n k : ℝ) =
        ((n - 3 + 2 * k : ℕ) : ℝ) * ((n + 1 - 2 * k : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) *
          ((((n + 1) ! * (n + 1 - 4)! : ℕ) : ℝ) /
            (((n + 1 - 2 * k)! * k ! * (k - 2)! * 2 ^ (2 * k - 2) : ℕ) : ℝ)) := by
      by_cases hle : 2 * k ≤ n
      · rw [ih k hk hle]
        have hsub1 : n + 1 - 2 * k = (n - 2 * k) + 1 := by omega
        have hsub4 : n + 1 - 4 = (n - 4) + 1 := by omega
        have hsub3 : n - 3 = (n - 4) + 1 := by omega
        rw [hsub1, hsub4, hsub3, Nat.factorial_succ (n - 2 * k), Nat.factorial_succ n,
          Nat.factorial_succ (n - 4)]
        push_cast
        have hne1 : ((n + 1 : ℝ)) ≠ 0 := by positivity
        have hne2 : (((n - 4 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have hne3 : (((n - 2 * k : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have hne4 : (((n - 2 * k)! : ℝ)) ≠ 0 := by positivity
        have hne5 : ((k ! : ℝ)) ≠ 0 := by positivity
        have hne6 : (((k - 2)! : ℝ)) ≠ 0 := by positivity
        have hne7 : ((2 : ℝ) ^ (2 * k - 2)) ≠ 0 := by positivity
        field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7]
      · have heq : 2 * k = n + 1 := by omega
        rw [cherryNum_eq_zero_of_gt hn (by omega), show n + 1 - 2 * k = 0 by omega]
        simp
    have hterm2 : ((n - 2 * (k - 1) : ℕ) : ℝ) * (cherryNum n (k - 1) : ℝ) =
        (4 * (k : ℝ) * ((k - 2 : ℕ) : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) *
          ((((n + 1) ! * (n + 1 - 4)! : ℕ) : ℝ) /
            (((n + 1 - 2 * k)! * k ! * (k - 2)! * 2 ^ (2 * k - 2) : ℕ) : ℝ)) := by
      by_cases hk2 : k = 2
      · subst hk2
        rw [cherryNum_eq_zero_of_lt hn (by omega)]
        simp
      · have hk3 : 3 ≤ k := by omega
        rw [ih (k - 1) (by omega) (by omega)]
        have hsub_n : n - 2 * (k - 1) = (n + 1 - 2 * k) + 1 := by omega
        have hsub4 : n + 1 - 4 = (n - 4) + 1 := by omega
        have hsub3 : n - 3 = (n - 4) + 1 := by omega
        have hk_eq : k = (k - 1) + 1 := by omega
        have hk2_eq : k - 2 = (k - 1 - 2) + 1 := by omega
        have hpow_eq : 2 * k - 2 = (2 * (k - 1) - 2) + 2 := by omega
        rw [hsub_n, hsub4, hsub3, hpow_eq, Nat.factorial_succ (n + 1 - 2 * k),
          Nat.factorial_succ n, Nat.factorial_succ (n - 4), pow_add]
        conv_rhs => rw [hk2_eq, Nat.factorial_succ (k - 1 - 2)]
        have hk_fac : k ! = k * (k - 1)! := by rw [hk_eq, Nat.factorial_succ, ← hk_eq]
        conv_rhs => rw [hk_fac]
        push_cast
        have hne1 : ((n + 1 : ℝ)) ≠ 0 := by positivity
        have hne2 : (((n - 4 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have hne3 : (((n + 1 - 2 * k : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have hne4 : (((n + 1 - 2 * k)! : ℝ)) ≠ 0 := by positivity
        have hne5 : (((k - 1)! : ℝ)) ≠ 0 := by positivity
        have hne6 : (((k - 1 - 2)! : ℝ)) ≠ 0 := by positivity
        have hne7 : ((2 : ℝ) ^ (2 * (k - 1) - 2)) ≠ 0 := by positivity
        have hne8 : (((k - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have hne9 : (((k - 1 - 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have hkc : ((k : ℝ)) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hk_eq
        rw [hkc]
        field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9]
    rw [hterm1, hterm2, ← add_mul]
    have hsum1 :
        ((n - 3 + 2 * k : ℕ) : ℝ) * ((n + 1 - 2 * k : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) +
        (4 * (k : ℝ) * ((k - 2 : ℕ) : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) = 1 := by
      have hne1 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hne2 : (((n - 3 : ℕ) : ℝ)) ≠ 0 := by
        have : 1 ≤ n - 3 := by omega
        exact_mod_cast (by omega : n - 3 ≠ 0)
      rw [Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub hkn,
        Nat.cast_sub (by omega : 2 ≤ k)]
      push_cast
      have hne1' : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hne2' : ((n : ℝ) - 3) ≠ 0 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hne1', hne2']
      ring
    rw [hsum1, one_mul]

/-- The recurrence for `uniformProb n (· = k)` (`n ≥ 4`, `k ≥ 1`). -/
private theorem uniformProb_succ {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) :
    uniformProb (n + 1) (· = k) =
      (((n - 3 + 2 * k : ℕ) : ℝ) / (2 * (n : ℝ) - 3)) * uniformProb n (· = k) +
      (((n - 2 * (k - 1) : ℕ) : ℝ) / (2 * (n : ℝ) - 3)) * uniformProb n (· = k - 1) := by
  rw [uniformProb_eq_cherryNum_div (n + 1) k (by omega),
    uniformProb_eq_cherryNum_div n k hn,
    uniformProb_eq_cherryNum_div n (k - 1) hn]
  have hrec : (cherryNum (n + 1) k : ℝ) =
      ((n - 3 + 2 * k : ℕ) : ℝ) * (cherryNum n k : ℝ) +
      ((n - 2 * (k - 1) : ℕ) : ℝ) * (cherryNum n (k - 1) : ℝ) := by
    exact_mod_cast cherryNum_succ hn hk
  have hd : ((2 * (n + 1) - 5)‼ : ℝ) = (2 * (n : ℝ) - 3) * ((2 * n - 5)‼ : ℝ) := by
    have h1 : 2 * (n + 1) - 5 = (2 * n - 5) + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two, Nat.cast_mul]
    congr 1
    rw [show 2 * n - 5 + 2 = 2 * n - 3 by omega, Nat.cast_sub (by omega : 3 ≤ 2 * n)]
    push_cast; ring
  have hne1 : (2 * (n : ℝ) - 3) ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne2 : ((2 * n - 5)‼ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos (2 * n - 5)).ne'
  rw [hrec, hd]
  field_simp [hne1, hne2]

/-- Total probability sums to 1 for `n ≥ 4`. -/
private theorem sum_uniformProb_eq_one (n : ℕ) (hn : 4 ≤ n) :
    ∑ k ∈ range (n.choose 2 + 1), uniformProb n (· = k) = 1 := by
  classical
  let : Finite (TreeClass n) := finite_treeClass n (by omega)
  let : Fintype (TreeClass n) := Fintype.ofFinite _
  unfold uniformProb
  rw [← Finset.sum_div]
  have hnum : ∑ k ∈ range (n.choose 2 + 1), (Nat.card (classesWith n (· = k)) : ℝ) =
      (Nat.card (TreeClass n) : ℝ) := by
    norm_cast
    have hfiber : ∀ k : ℕ, Nat.card (classesWith n (· = k)) =
        ((Finset.univ : Finset (TreeClass n)).filter fun q => classCherryCount n q = k).card := by
      intro k
      rw [classesWith_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    simp_rw [hfiber]
    rw [← Finset.card_biUnion (fun a _ b _ hab => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro q h1 h2
      exact hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    have huniv : (range (n.choose 2 + 1)).biUnion
        (fun k => (Finset.univ : Finset (TreeClass n)).filter fun q => classCherryCount n q = k) =
        Finset.univ := by
      ext q; simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨classCherryCount n q, Nat.lt_succ_of_le (classCherryCount_le n q), rfl⟩
    rw [huniv, card_univ, Nat.card_eq_fintype_card]
  rw [hnum, div_self]
  rw [nat_card_unrootedBinaryTree n (by omega)]
  exact_mod_cast (Nat.doubleFactorial_pos (2 * n - 5)).ne'

/-- Second factorial moment `E[C_n (C_n - 1)]` for `n ≥ 4`. -/
private theorem sum_cherry_falling_two (n : ℕ) (hn : 4 ≤ n) :
    ∑ k ∈ range (n.choose 2 + 1), (k : ℝ) * ((k : ℝ) - 1) * uniformProb n (· = k) =
      (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / (4 * (2 * n - 5) * (2 * n - 7)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    -- At `n = 4`, only `k = 2` has nonzero probability (`uniformProb 4 (· = 2) = 1`).
    rw [sum_eq_single 2]
    · rw [uniformProb_eq_cherryNum_div 4 2 le_rfl, cherryNum_four_two]
      norm_num [Nat.doubleFactorial]
    · intro k _ hk2
      have hz : cherryNum 4 k = 0 := by
        by_cases hlt : k < 2
        · exact cherryNum_eq_zero_of_lt le_rfl hlt
        · exact cherryNum_eq_zero_of_gt le_rfl (by omega)
      rw [uniformProb_eq_cherryNum_div 4 k le_rfl, hz]; simp
    · intro h; simp only [mem_range] at h; norm_num [Nat.choose] at h
  | succ n hn ih =>
    -- Expand `uniformProb (n + 1) (· = k)` using `uniformProb_succ`.
    have hprob0 : ∀ m k : ℕ, 4 ≤ m → (k < 2 ∨ m < 2 * k) → uniformProb m (· = k) = 0 := by
      intro m k hm hbad
      rw [uniformProb_eq_cherryNum_div m k hm]
      rcases hbad with h1 | h2
      · rw [cherryNum_eq_zero_of_lt hm h1]; simp
      · rw [cherryNum_eq_zero_of_gt hm h2]; simp
    -- Restrict the sum to `k ∈ Icc 2 n` (since `2 * k ≤ n + 1 → k ≤ n ≤ (n+1).choose 2`).
    have hrestrict : ∀ m : ℕ, 4 ≤ m → ∀ f : ℕ → ℝ,
        ∑ k ∈ range (m.choose 2 + 1), f k * uniformProb m (· = k) =
        ∑ k ∈ range (m + 1), f k * uniformProb m (· = k) := by
      intro m hm f
      have hle : m ≤ m.choose 2 := by
        rw [Nat.choose_two_right]
        have : 2 * m ≤ m * (m - 1) := by
          cases m with
          | zero => omega
          | succ m' => simp only [Nat.add_sub_cancel]; nlinarith
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      rw [← sum_subset (range_mono (by omega : m + 1 ≤ m.choose 2 + 1))]
      intro k _ hk_not
      rw [mem_range] at hk_not
      rw [hprob0 m k hm (Or.inr (by omega)), mul_zero]
    rw [hrestrict (n + 1) (by omega)]
    have hsplit : ∑ k ∈ range (n + 2), (k : ℝ) * ((k : ℝ) - 1) * uniformProb (n + 1) (· = k) =
        (∑ k ∈ range (n + 1),
          ((k : ℝ) * ((k : ℝ) - 1) * (((n : ℝ) - 3 + 2 * k) / (2 * (n : ℝ) - 3)) +
           ((k : ℝ) + 1) * (k : ℝ) * (((n : ℝ) - 2 * k) / (2 * (n : ℝ) - 3))) *
          uniformProb n (· = k)) := by
      -- Peel `k = 0` (which gives 0), then split the recurrence sum and reindex the second sum.
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ k ∈ range (n + 1),
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * uniformProb (n + 1) (· = k + 1) =
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) *
            (((n : ℝ) - 3 + 2 * ((k + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) - 3)) *
            uniformProb n (· = k + 1) +
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) *
            (((n : ℝ) - 2 * (k : ℝ)) / (2 * (n : ℝ) - 3)) *
            uniformProb n (· = k) := by
        intro k _
        rw [uniformProb_succ hn (by omega)]
        simp only [Nat.add_sub_cancel]
        by_cases hkn : 2 * k ≤ n
        · have h1 : ((n - 3 + 2 * (k + 1) : ℕ) : ℝ) = (n : ℝ) - 3 + 2 * ((k + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; ring
          have h2 : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
            rw [Nat.cast_sub hkn]; push_cast; ring
          rw [h1, h2]; ring
        · rw [hprob0 n (k + 1) hn (Or.inr (by omega)), hprob0 n k hn (Or.inr (by omega))]
          ring
      rw [sum_congr rfl hterm, sum_add_distrib]
      -- Shift the first sum back by 1 (the `k = 0` term is 0 and the `k = n + 1` term is 0).
      have hshift1 : ∑ k ∈ range (n + 1),
            ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) *
              (((n : ℝ) - 3 + 2 * ((k + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) - 3)) *
              uniformProb n (· = k + 1) =
          ∑ k ∈ range (n + 1),
            (k : ℝ) * ((k : ℝ) - 1) * (((n : ℝ) - 3 + 2 * k) / (2 * (n : ℝ) - 3)) *
              uniformProb n (· = k) := by
        have h1 : ∑ k ∈ range (n + 2),
              (k : ℝ) * ((k : ℝ) - 1) * (((n : ℝ) - 3 + 2 * k) / (2 * (n : ℝ) - 3)) *
                uniformProb n (· = k) =
            ∑ k ∈ range (n + 1),
              ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) *
                (((n : ℝ) - 3 + 2 * ((k + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) - 3)) *
                uniformProb n (· = k + 1) := by
          rw [sum_range_succ']; simp
        rw [← h1, sum_range_succ, hprob0 n (n + 1) hn (Or.inr (by omega)), mul_zero, add_zero]
      rw [hshift1, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      push_cast; ring
    rw [hsplit]
    -- Simplify the integrand: `k(k-1)(n - 3 + 2k) + (k+1)k(n - 2k) = (2n - 7)k(k-1) + 2(n - 2)k`!
    have hsimp : ∑ k ∈ range (n + 1),
          ((k : ℝ) * ((k : ℝ) - 1) * (((n : ℝ) - 3 + 2 * k) / (2 * (n : ℝ) - 3)) +
           ((k : ℝ) + 1) * (k : ℝ) * (((n : ℝ) - 2 * k) / (2 * (n : ℝ) - 3))) *
          uniformProb n (· = k) =
        (((2 * (n : ℝ) - 7) / (2 * (n : ℝ) - 3)) *
          ∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * uniformProb n (· = k)) +
        (((2 * (n : ℝ) - 4) / (2 * (n : ℝ) - 3)) *
          ∑ k ∈ range (n + 1), (k : ℝ) * uniformProb n (· = k)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      have hne : (2 * (n : ℝ) - 3) ≠ 0 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hne]; ring
    rw [hsimp, ← hrestrict n hn (fun k => (k : ℝ) * ((k : ℝ) - 1)),
      ← hrestrict n hn (fun k => (k : ℝ)), ih]
    have hmean : ∑ k ∈ range (n.choose 2 + 1), (k : ℝ) * uniformProb n (· = k) =
        (n : ℝ) * (n - 1) / (2 * (2 * n - 5)) := cherryMean_eq n hn
    rw [hmean]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hne1 : (2 * (n : ℝ) - 3) ≠ 0 := by linarith
    have hne2 : (2 * (n : ℝ) - 5) ≠ 0 := by linarith
    have hne3 : (2 * (n : ℝ) - 7) ≠ 0 := by linarith
    push_cast
    have hne4 : (2 * ((n : ℝ) + 1) - 5) ≠ 0 := by linarith
    have hne5 : (2 * ((n : ℝ) + 1) - 7) ≠ 0 := by linarith
    field_simp [hne1, hne2, hne3, hne4, hne5]
    ring

end CherryDistributionComplete

open CherryDistributionComplete

/-- **Distribution of the cherry count** (McKenzie and Steel 2000, Theorem 4(a), due to Hendy
and Penny 1982): under the uniform model on `n ≥ 4` taxa, for `2 ≤ k` with `2 k ≤ n`,
`P[C_n = k] = n! (n - 2)! (n - 4)! 2 ^ (n - 2 k) / ((n - 2 k)! (2 n - 4)! k! (k - 2)!)`.

Source: McKenzie and Steel (2000), Theorem 4(a). -/
public theorem uniformProb_cherryCount_eq (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (hkn : 2 * k ≤ n) :
    uniformProb n (· = k) =
      ((n ! * (n - 2)! * (n - 4)! * 2 ^ (n - 2 * k) : ℕ) : ℝ) /
        ((n - 2 * k)! * (2 * n - 4)! * k ! * (k - 2)! : ℕ) := by
  rw [uniformProb_eq_cherryNum_div n k hn, cherryNum_closed_form n hn k hk hkn]
  have hdf : ((2 * n - 4)! : ℝ) =
      (2 : ℝ) ^ (n - 2) * ((n - 2)! : ℝ) * ((2 * n - 5)‼ : ℝ) := by
    have h1 : 2 * n - 4 = 2 * (n - 2) := by omega
    have h2 : 2 * (n - 2) - 1 = 2 * n - 5 := by omega
    rw [h1, doubleFactorial_mul_pow_factorial (n - 2), h2]
    push_cast; rfl
  have hpow : (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 2 * k) * (2 : ℝ) ^ (2 * k - 2) := by
    rw [← pow_add, show n - 2 * k + (2 * k - 2) = n - 2 by omega]
  push_cast
  rw [hdf, hpow]
  have hne1 : ((n - 2 * k)! : ℝ) ≠ 0 := by positivity
  have hne2 : ((n - 2)! : ℝ) ≠ 0 := by positivity
  have hne3 : ((2 * n - 5)‼ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos (2 * n - 5)).ne'
  have hne4 : (k ! : ℝ) ≠ 0 := by positivity
  have hne5 : ((k - 2)! : ℝ) ≠ 0 := by positivity
  have hne6 : (2 : ℝ) ^ (n - 2 * k) ≠ 0 := by positivity
  have hne7 : (2 : ℝ) ^ (2 * k - 2) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7]

/-- **Variance of the cherry count** (McKenzie and Steel 2000, Theorem 4(b), via Steel 1988):
under the uniform model on `n ≥ 4` taxa,
`Var[C_n] = n (n - 1) (n - 4) (n - 5) / (2 (2 n - 5) ^ 2 (2 n - 7))`.

Source: McKenzie and Steel (2000), Theorem 4(b). -/
public theorem cherryVariance_eq (n : ℕ) (hn : 4 ≤ n) :
    cherryVariance n =
      (n : ℝ) * (n - 1) * (n - 4) * (n - 5) / (2 * (2 * n - 5) ^ 2 * (2 * n - 7)) := by
  have hvar : cherryVariance n =
      (∑ k ∈ range (n.choose 2 + 1), (k : ℝ) * ((k : ℝ) - 1) * uniformProb n (· = k)) +
      cherryMean n - (cherryMean n) ^ 2 := by
    unfold cherryVariance
    have hexp : ∑ k ∈ range (n.choose 2 + 1), ((k : ℝ) - cherryMean n) ^ 2 * uniformProb n (· = k) =
        (∑ k ∈ range (n.choose 2 + 1), (k : ℝ) * ((k : ℝ) - 1) * uniformProb n (· = k)) +
        (1 - 2 * cherryMean n) * (∑ k ∈ range (n.choose 2 + 1), (k : ℝ) * uniformProb n (· = k)) +
        (cherryMean n) ^ 2 * (∑ k ∈ range (n.choose 2 + 1), uniformProb n (· = k)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      ring
    rw [hexp, sum_uniformProb_eq_one n hn]
    change _ + (1 - 2 * cherryMean n) * cherryMean n + (cherryMean n) ^ 2 * 1 = _
    ring
  rw [hvar, sum_cherry_falling_two n hn, cherryMean_eq n hn]
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < 2 * (n : ℝ) - 5 := by linarith
  have h2 : (0 : ℝ) < 2 * (n : ℝ) - 7 := by linarith
  rw [div_pow, div_add_div _ _ (by positivity) (by positivity),
    div_sub_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ### Part 3: Local CLT (Stirling), Riemann sum, Chebyshev, and Corollary 5 -/

namespace CherryDistributionComplete

/-- Event probability equals the sum of point probabilities over `range (n.choose 2 + 1)`. -/
private theorem uniformProb_eq_sum_filter (n : ℕ) (hn : 4 ≤ n) (P : ℕ → Prop)
    [DecidablePred P] :
    uniformProb n P = ∑ k ∈ (range (n.choose 2 + 1)).filter P, uniformProb n (· = k) := by
  classical
  let : Finite (TreeClass n) := finite_treeClass n (by omega)
  let : Fintype (TreeClass n) := Fintype.ofFinite _
  unfold uniformProb
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  rw [classesWith_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfiber : ∀ k : ℕ, Nat.card (classesWith n (· = k)) =
      ((Finset.univ : Finset (TreeClass n)).filter fun q => classCherryCount n q = k).card := by
    intro k
    rw [classesWith_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  simp_rw [hfiber]
  rw [← Finset.card_biUnion (fun a _ b _ hab => by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro q h1 h2
    exact hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, Set.mem_ofPred_eq]
  constructor
  · intro hPq
    exact ⟨classCherryCount n q, ⟨Nat.lt_succ_of_le (classCherryCount_le n q), hPq⟩, rfl⟩
  · rintro ⟨k, ⟨_, hPk⟩, hqk⟩
    rwa [hqk]

private theorem uniformProb_nonneg (n : ℕ) (P : ℕ → Prop) : 0 ≤ uniformProb n P := by
  unfold uniformProb; positivity

/-- Chebyshev's inequality for `cherryCount`: for `n ≥ 4` and `a > 0`,
`P[|C_n - E[C_n]| ≥ a] ≤ Var[C_n] / a ^ 2`. -/
private theorem chebyshev_cherry (n : ℕ) (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a) :
    uniformProb n (fun c => a ≤ |(c : ℝ) - cherryMean n|) ≤ cherryVariance n / a ^ 2 := by
  classical
  rw [le_div_iff₀ (pow_pos ha 2), uniformProb_eq_sum_filter n hn, Finset.sum_mul]
  unfold cherryVariance
  calc ∑ k ∈ (range (n.choose 2 + 1)).filter (fun c : ℕ => a ≤ |(c : ℝ) - cherryMean n|),
          uniformProb n (· = k) * a ^ 2
      ≤ ∑ k ∈ (range (n.choose 2 + 1)).filter (fun c : ℕ => a ≤ |(c : ℝ) - cherryMean n|),
          ((k : ℝ) - cherryMean n) ^ 2 * uniformProb n (· = k) := by
        apply sum_le_sum
        intro k hk
        have hka : a ≤ |(k : ℝ) - cherryMean n| := (mem_filter.mp hk).2
        have hsq : a ^ 2 ≤ ((k : ℝ) - cherryMean n) ^ 2 := by
          rw [← sq_abs ((k : ℝ) - cherryMean n)]
          exact pow_le_pow_left₀ ha.le hka 2
        rw [mul_comm (uniformProb n (· = k))]
        exact mul_le_mul_of_nonneg_right hsq (uniformProb_nonneg n _)
    _ ≤ ∑ k ∈ range (n.choose 2 + 1),
          ((k : ℝ) - cherryMean n) ^ 2 * uniformProb n (· = k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          mul_nonneg (sq_nonneg _) (uniformProb_nonneg n _)

/-- Elementary Taylor bound: for `|v| ≤ 1 / 2`, `|log (1 + v) - (v - v ^ 2 / 2)| ≤ 2 * |v| ^ 3`. -/
private theorem abs_log_one_add_sub_le {v : ℝ} (hv : |v| ≤ 1 / 2) :
    |Real.log (1 + v) - (v - v ^ 2 / 2)| ≤ 2 * |v| ^ 3 := by
  have hv1 : -(1 / 2) ≤ v ∧ v ≤ 1 / 2 := abs_le.mp hv
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (HasDerivAt.log (hasDerivAt_id t |>.const_add 1) hpos.ne').congr_deriv (by dsimp; ring)
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      have := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
      exact this.congr_deriv (by ring)
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    field_simp [hpos.ne']
    ring
  -- Apply MVT on `[0, v]` (if `0 ≤ v`) or `[v, 0]` (if `v ≤ 0`).
  by_cases hv0 : 0 ≤ v
  · by_cases hvz : v = 0
    · subst hvz; simp
    · have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
      have hcont : ContinuousOn f (Set.Icc 0 v) := fun t ht =>
        (hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ 2 / (1 + t)) hvpos
        hcont (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [hf0, sub_zero, sub_zero, eq_div_iff hvpos.ne'] at hslope
      have hfv : f v = c ^ 2 / (1 + c) * v := hslope.symm
      rw [show Real.log (1 + v) - (v - v ^ 2 / 2) = f v from rfl, hfv, abs_mul,
        abs_of_nonneg hv0, abs_div, abs_of_nonneg (sq_nonneg c),
        abs_of_pos (by linarith [hc.1] : (0 : ℝ) < 1 + c)]
      have hc_le : c ^ 2 ≤ v ^ 2 := by nlinarith [hc.1, hc.2]
      have hdiv_le : c ^ 2 / (1 + c) ≤ 2 * v ^ 2 := by
        rw [div_le_iff₀ (by linarith [hc.1] : (0 : ℝ) < 1 + c)]
        nlinarith [hc.1, hc.2]
      nlinarith
  · push Not at hv0
    have hcont : ContinuousOn f (Set.Icc v 0) := fun t ht =>
      (hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ 2 / (1 + t)) hv0
      hcont (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [hf0, zero_sub, zero_sub, eq_div_iff (by linarith : (-v) ≠ 0)] at hslope
    have hfv : f v = c ^ 2 / (1 + c) * v := by linarith
    rw [show Real.log (1 + v) - (v - v ^ 2 / 2) = f v from rfl, hfv, abs_mul,
      abs_div, abs_of_nonneg (sq_nonneg c),
      abs_of_pos (by linarith [hc.1, hv1.1] : (0 : ℝ) < 1 + c)]
    have hc_le : c ^ 2 ≤ v ^ 2 := by nlinarith [hc.1, hc.2]
    have hdiv_le : c ^ 2 / (1 + c) ≤ 2 * v ^ 2 := by
      rw [div_le_iff₀ (by linarith [hc.1, hv1.1] : (0 : ℝ) < 1 + c)]
      nlinarith [hc.1, hc.2, hv1.1]
    have hsq : |v| ^ 2 = v ^ 2 := sq_abs v
    rw [show |v| ^ 3 = |v| ^ 2 * |v| by ring, hsq]
    linarith [mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg v)]

/-- For `|u| ≤ 1 / 2`, `|(1 - u) * log (1 - u) + (1 + u) * log (1 + u) - u ^ 2| ≤ 6 * |u| ^ 3`. -/
private theorem abs_entropy_sub_sq_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2| ≤ 6 * |u| ^ 3 := by
  have h1 := abs_log_one_add_sub_le hu
  have h2 := abs_log_one_add_sub_le (v := -u) (by simpa using hu)
  have hre : (1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2 =
      (1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2)) +
      (1 - u) * (Real.log (1 + (-u)) - (-u - (-u) ^ 2 / 2)) := by
    rw [sub_eq_add_neg (1 : ℝ) u]; ring
  rw [hre]
  have hu1 : |1 + u| ≤ 3 / 2 := by
    have := abs_le.mp hu; rw [abs_le]; constructor <;> linarith
  have hu2 : |1 - u| ≤ 3 / 2 := by
    have := abs_le.mp hu; rw [abs_le]; constructor <;> linarith
  have hb1 : |(1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2))| ≤ 3 * |u| ^ 3 := by
    rw [abs_mul]
    calc |1 + u| * |Real.log (1 + u) - (u - u ^ 2 / 2)|
        ≤ (3 / 2) * (2 * |u| ^ 3) := mul_le_mul hu1 h1 (abs_nonneg _) (by norm_num)
      _ = 3 * |u| ^ 3 := by ring
  have hb2 : |(1 - u) * (Real.log (1 + (-u)) - (-u - (-u) ^ 2 / 2))| ≤ 3 * |u| ^ 3 := by
    rw [abs_mul]
    have h2' : |Real.log (1 + (-u)) - (-u - (-u) ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
      simpa [abs_neg] using h2
    calc |1 - u| * |Real.log (1 + (-u)) - (-u - (-u) ^ 2 / 2)|
        ≤ (3 / 2) * (2 * |u| ^ 3) := mul_le_mul hu2 h2' (abs_nonneg _) (by norm_num)
      _ = 3 * |u| ^ 3 := by ring
  linarith [abs_add_le
    ((1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2)))
    ((1 - u) * (Real.log (1 + (-u)) - (-u - (-u) ^ 2 / 2)))]

/-- Standard normal PDF `gaussianPDFReal 0 1` is 1-Lipschitz. -/
private theorem abs_gaussianPDFReal_sub_le (s t : ℝ) :
    |gaussianPDFReal 0 1 s - gaussianPDFReal 0 1 t| ≤ |s - t| := by
  let g : ℝ → ℝ := gaussianPDFReal 0 1
  have hderiv : ∀ x : ℝ, HasDerivAt g (-x * g x) x := by
    intro x
    have hg : g = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by
      funext y; simp [g, gaussianPDFReal]
    rw [hg]
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      exact this.congr_deriv (by ring)
    have h2 := (h1.exp).const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
    refine h2.congr_deriv ?_
    ring
  have hderiv_le : ∀ x : ℝ, |-x * g x| ≤ 1 := by
    intro x
    rw [abs_mul, abs_neg, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
    have hexp : |x| * Real.exp (-(x ^ 2) / 2) ≤ 1 := by
      have h1 : |x| ≤ Real.exp (x ^ 2 / 2) := by
        have hle : |x| ≤ 1 + x ^ 2 / 2 := by
          have : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
          have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
          nlinarith
        exact hle.trans (by linarith [Real.add_one_le_exp (x ^ 2 / 2)])
      have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
      rw [neg_div, Real.exp_neg]
      calc |x| * (Real.exp (x ^ 2 / 2))⁻¹ ≤ Real.exp (x ^ 2 / 2) * (Real.exp (x ^ 2 / 2))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    have h1 : |x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2) / 2)) := by ring
    rw [h1]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2) / 2))
        ≤ 1 * 1 := mul_le_mul hinv hexp (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hdiff : Differentiable ℝ g := fun x => (hderiv x).differentiableAt
  have hlip : ∀ a b : ℝ, a ≤ b → |g b - g a| ≤ b - a := by
    intro a b hab
    by_cases heq : a = b
    · subst heq; simp
    · have hlt : a < b := lt_of_le_of_ne hab heq
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x => -x * g x) hlt
        hdiff.continuous.continuousOn (fun x _ => hderiv x)
      rw [eq_div_iff (by linarith : b - a ≠ 0)] at hslope
      rw [← hslope, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b - a)]
      calc |-c * g c| * (b - a) ≤ 1 * (b - a) :=
            mul_le_mul_of_nonneg_right (hderiv_le c) (by linarith)
        _ = b - a := one_mul _
  rcases le_total s t with hst | hts
  · rw [show |s - t| = t - s by rw [abs_sub_comm, abs_of_nonneg (by linarith)],
      abs_sub_comm]
    exact hlip s t hst
  · rw [show |s - t| = s - t by rw [abs_of_nonneg (by linarith)]]
    exact hlip t s hts

private theorem stirlingSeq_pos (m : ℕ) (hm : 0 < m) : 0 < Stirling.stirlingSeq m := by
  unfold Stirling.stirlingSeq; positivity

/-- Algebraic factorization of `√(n/16) * uniformProb n (· = k)` into `gaussianPDFReal 0 1 t`
times four asymptotically-unit factors `Q1 * Q2 * Q3 * Q4`. -/
private theorem local_clt_factor_eq {n k : ℕ} (hn100 : 100 ≤ n) (hk_ge2 : 2 ≤ k)
    (h2k_le : 2 * k ≤ n) (hn2k_pos : (0 : ℝ) < ((n - 2 * k : ℕ) : ℝ))
    {t u : ℝ} (hu_def : u = t / Real.sqrt (n : ℝ)) (hu_quarter : |u| ≤ 1 / 4)
    (hk_eq : (k : ℝ) = (n : ℝ) / 4 * (1 + u))
    (hn2k_eq : ((n : ℝ) - 2 * (k : ℝ)) = (n : ℝ) / 2 * (1 - u)) :
    Real.sqrt ((n : ℝ) / 16) * uniformProb n (· = k) =
      gaussianPDFReal 0 1 t *
        ((((2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
            ((k : ℝ) * ((k : ℝ) - 1))) /
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)))) *
         ((Stirling.stirlingSeq n / Real.sqrt Real.pi) ^ 3 /
          ((Stirling.stirlingSeq (n - 2 * k) / Real.sqrt Real.pi) *
           (Stirling.stirlingSeq (2 * n) / Real.sqrt Real.pi) *
           (Stirling.stirlingSeq k / Real.sqrt Real.pi) ^ 2)) *
         (Real.sqrt (1 - u) * (1 + u))⁻¹ *
         Real.exp
           (-((n : ℝ) / 2) *
             ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrt16 : Real.sqrt ((n : ℝ) / 16) = Real.sqrt (n : ℝ) / 4 := by
    rw [Real.sqrt_div hn_pos.le, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have hstirl_eq : ∀ m : ℕ, 0 < m →
      (m ! : ℝ) =
        Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    intro m hm
    unfold Stirling.stirlingSeq
    have hne1 : Real.sqrt (2 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    field_simp [hne1, hne2]
  have hfac_n2 : ((n - 2)! : ℝ) = (n ! : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h : n ! = n * (n - 1) * (n - 2)! := by
      have h1 : n = (n - 2) + 2 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      have h2 : n - 1 = (n - 2) + 1 := by omega
      rw [← h1, ← h2]; ring
    have hn1 : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      nlinarith
    rw [eq_div_iff hn1]
    have h' : (n ! : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2)! : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
    linarith
  have hfac_n4 : ((n - 4)! : ℝ) =
      (n ! : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    have h : n ! = n * (n - 1) * (n - 2) * (n - 3) * (n - 4)! := by
      have h1 : n = (n - 4) + 4 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      have h2 : n - 1 = (n - 4) + 3 := by omega
      have h3 : n - 2 = (n - 4) + 2 := by omega
      have h4 : n - 3 = (n - 4) + 1 := by omega
      rw [← h1, ← h2, ← h3, ← h4]; ring
    have hne : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) ≠ 0 := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
        (by linarith)
    rw [eq_div_iff hne]
    have h' : (n ! : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) *
        ((n - 3 : ℕ) : ℝ) * ((n - 4)! : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n)] at h'
    push_cast at h'; linarith
  have hfac_2n4 : ((2 * n - 4)! : ℝ) =
      ((2 * n)! : ℝ) /
        ((2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3)) := by
    have h : (2 * n)! = (2 * n) * (2 * n - 1) * (2 * n - 2) * (2 * n - 3) * (2 * n - 4)! := by
      have h1 : 2 * n = (2 * n - 4) + 4 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      have h2 : 2 * n - 1 = (2 * n - 4) + 3 := by omega
      have h3 : 2 * n - 2 = (2 * n - 4) + 2 := by omega
      have h4 : 2 * n - 3 = (2 * n - 4) + 1 := by omega
      rw [← h1, ← h2, ← h3, ← h4]; ring
    have hne : (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) ≠ 0 := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
        (by linarith)
    rw [eq_div_iff hne]
    have h' : ((2 * n)! : ℝ) = (2 * n : ℕ) * ((2 * n - 1 : ℕ) : ℝ) * ((2 * n - 2 : ℕ) : ℝ) *
        ((2 * n - 3 : ℕ) : ℝ) * ((2 * n - 4)! : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 2 ≤ 2 * n),
      Nat.cast_sub (by omega : 3 ≤ 2 * n)] at h'
    push_cast at h'; linarith
  have hfac_k2 : ((k - 2)! : ℝ) = (k ! : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    have h : k ! = k * (k - 1) * (k - 2)! := by
      have h1 : k = (k - 2) + 2 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      have h2 : k - 1 = (k - 2) + 1 := by omega
      rw [← h1, ← h2]; ring
    have hne : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      nlinarith
    rw [eq_div_iff hne]
    have h' : (k ! : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2)! : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h'
    linarith
  let Q1 : ℝ :=
    ((2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
      ((k : ℝ) * ((k : ℝ) - 1))) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)))
  let Q2 : ℝ :=
    (Stirling.stirlingSeq n / Real.sqrt Real.pi) ^ 3 /
    ((Stirling.stirlingSeq (n - 2 * k) / Real.sqrt Real.pi) *
     (Stirling.stirlingSeq (2 * n) / Real.sqrt Real.pi) *
     (Stirling.stirlingSeq k / Real.sqrt Real.pi) ^ 2)
  let Q3 : ℝ := (Real.sqrt (1 - u) * (1 + u))⁻¹
  let Q4 : ℝ := Real.exp
    (-((n : ℝ) / 2) * ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2))
  change Real.sqrt ((n : ℝ) / 16) * uniformProb n (· = k) =
    gaussianPDFReal 0 1 t * (Q1 * Q2 * Q3 * Q4)
  rw [uniformProb_cherryCount_eq n k (by omega) hk_ge2 h2k_le]
  push_cast
  rw [hfac_n2, hfac_n4, hfac_2n4, hfac_k2]
  rw [hstirl_eq n (by omega), hstirl_eq (2 * n) (by omega),
    hstirl_eq k (by omega), hstirl_eq (n - 2 * k) (by
      have : (0 : ℝ) < ((n - 2 * k : ℕ) : ℝ) := hn2k_pos
      exact_mod_cast this)]
  have hpow_cancel :
      (((n : ℝ) / Real.exp 1) ^ n) ^ 3 * (2 : ℝ) ^ (n - 2 * k) /
      ((((n - 2 * k : ℕ) : ℝ) / Real.exp 1) ^ (n - 2 * k) *
       (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) *
       (((k : ℝ) / Real.exp 1) ^ k) ^ 2) =
      Real.exp (-(t ^ 2) / 2) * Q4 := by
    have h1u : 0 < 1 - u := by have := (abs_le.mp hu_quarter).2; linarith
    have h2u : 0 < 1 + u := by have := (abs_le.mp hu_quarter).1; linarith
    have hn2k_cast : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) / 2 * (1 - u) := by
      rw [Nat.cast_sub h2k_le]; push_cast; exact hn2k_eq
    have h2n_cast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    have hexp_eq : Real.exp (-(t ^ 2) / 2) * Q4 =
        ((1 - u) ^ (n - 2 * k) * (1 + u) ^ (2 * k))⁻¹ := by
      dsimp only [Q4]
      rw [← Real.exp_add]
      have hu2 : (n : ℝ) / 2 * u ^ 2 = t ^ 2 / 2 := by
        rw [hu_def, div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      have harg : -(t ^ 2) / 2 + -((n : ℝ) / 2) *
          ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2) =
          -(Real.log (1 - u) * ((n - 2 * k : ℕ) : ℝ) +
            Real.log (1 + u) * ((2 * k : ℕ) : ℝ)) := by
        rw [hn2k_cast]; push_cast; rw [hk_eq]
        have : -(t ^ 2) / 2 + (n : ℝ) / 2 * u ^ 2 = 0 := by linarith
        linarith
      rw [harg, Real.exp_neg, Real.exp_add,
        ← Real.rpow_def_of_pos h1u, ← Real.rpow_def_of_pos h2u,
        Real.rpow_natCast, Real.rpow_natCast]
    rw [hexp_eq, hn2k_cast, hk_eq, h2n_cast]
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hne_n : (n : ℝ) ≠ 0 := hn_pos.ne'
    simp only [div_pow, mul_pow, ← pow_mul]
    have hpow_n : (n : ℝ) ^ (n - 2 * k) * (n : ℝ) ^ (2 * n) * (n : ℝ) ^ (k * 2) =
        (n : ℝ) ^ (n * 3) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_e : (Real.exp 1) ^ (n - 2 * k) * (Real.exp 1) ^ (2 * n) *
        (Real.exp 1) ^ (k * 2) = (Real.exp 1) ^ (n * 3) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_2 : ((2 : ℝ) ^ (n - 2 * k))⁻¹ * (2 : ℝ) ^ (2 * n) *
        ((4 : ℝ) ^ (k * 2))⁻¹ = (2 : ℝ) ^ (n - 2 * k) := by
      have h4 : (4 : ℝ) ^ (k * 2) = (2 : ℝ) ^ (4 * k) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
      rw [h4]
      have h2ne : (2 : ℝ) ^ (n - 2 * k) ≠ 0 := by positivity
      have h4ne : (2 : ℝ) ^ (4 * k) ≠ 0 := by positivity
      rw [inv_mul_eq_div, ← div_eq_mul_inv, div_div, div_eq_iff (mul_ne_zero h2ne h4ne),
        ← pow_add, ← pow_add]
      congr 1; omega
    have hpow_u : (1 + u) ^ (k * 2) = (1 + u) ^ (2 * k) := by congr 1; ring
    have h1une : (1 - u) ^ (n - 2 * k) ≠ 0 := by positivity
    have h2une : (1 + u) ^ (2 * k) ≠ 0 := by positivity
    have hne_4k : (4 : ℝ) ^ (k * 2) ≠ 0 := by positivity
    have hne_2n : (2 : ℝ) ^ (n - 2 * k) ≠ 0 := by positivity
    have hne_en : (Real.exp 1) ^ (n * 3) ≠ 0 := by positivity
    have hne_nn : (n : ℝ) ^ (n * 3) ≠ 0 := by positivity
    rw [hpow_u]
    have hden_eq :
        (((n : ℝ) ^ (n - 2 * k) / (2 : ℝ) ^ (n - 2 * k)) * (1 - u) ^ (n - 2 * k) /
          (Real.exp 1) ^ (n - 2 * k)) *
        ((2 : ℝ) ^ (2 * n) * (n : ℝ) ^ (2 * n) / (Real.exp 1) ^ (2 * n)) *
        (((n : ℝ) ^ (k * 2) / (4 : ℝ) ^ (k * 2)) * (1 + u) ^ (2 * k) /
          (Real.exp 1) ^ (k * 2)) =
        ((n : ℝ) ^ (n * 3) / (Real.exp 1) ^ (n * 3)) * (2 : ℝ) ^ (n - 2 * k) *
          ((1 - u) ^ (n - 2 * k) * (1 + u) ^ (2 * k)) := by
      conv_rhs => rw [← hpow_n, ← hpow_e, ← hpow_2]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hden_eq]
    field_simp [hne_nn, hne_en, hne_2n, h1une, h2une]
  have hsqrt_cancel :
      Real.sqrt ((n : ℝ) / 16) *
      (Real.sqrt (2 * (n : ℝ)) ^ 3 /
        (Real.sqrt (2 * ((n - 2 * k : ℕ) : ℝ)) * Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) *
          Real.sqrt (2 * (k : ℝ)) ^ 2)) =
      (Real.sqrt 2)⁻¹ * Q3 := by
    have h1u : 0 < 1 - u := by have := (abs_le.mp hu_quarter).2; linarith
    have h2u : 0 < 1 + u := by have := (abs_le.mp hu_quarter).1; linarith
    have hn2k_cast : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) / 2 * (1 - u) := by
      rw [Nat.cast_sub h2k_le]; push_cast; exact hn2k_eq
    have h2n_cast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [hsqrt16, hn2k_cast, h2n_cast, hk_eq]
    have h1 : 2 * ((n : ℝ) / 2 * (1 - u)) = (n : ℝ) * (1 - u) := by ring
    have h2 : 2 * (2 * (n : ℝ)) = 4 * (n : ℝ) := by ring
    have h3 : 2 * ((n : ℝ) / 4 * (1 + u)) = (n : ℝ) / 2 * (1 + u) := by ring
    rw [h1, h2, h3, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / 2 * (1 + u)),
      Real.sqrt_mul hn_pos.le (1 - u), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (n : ℝ),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      pow_succ, Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ)),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (n : ℝ)]
    dsimp only [Q3]
    have hne_sn : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
    have hne_s2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hne_s1u : Real.sqrt (1 - u) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
    have hne_2u : 1 + u ≠ 0 := h2u.ne'
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsq_2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne_sn, hne_s2, hne_s1u, hne_2u, hn_pos.ne']
    nlinarith [hsq_n, hsq_2]
  have hstirl_cancel :
      Stirling.stirlingSeq n ^ 3 /
        (Stirling.stirlingSeq (n - 2 * k) * Stirling.stirlingSeq (2 * n) *
          Stirling.stirlingSeq k ^ 2) =
      (Real.sqrt Real.pi)⁻¹ * Q2 := by
    dsimp only [Q2]
    have hne_n : Stirling.stirlingSeq n ≠ 0 := (stirlingSeq_pos n (by omega)).ne'
    have hne_2n : Stirling.stirlingSeq (2 * n) ≠ 0 :=
      (stirlingSeq_pos (2 * n) (by omega)).ne'
    have hne_k : Stirling.stirlingSeq k ≠ 0 := (stirlingSeq_pos k (by omega)).ne'
    have hne_n2k : Stirling.stirlingSeq (n - 2 * k) ≠ 0 :=
      (stirlingSeq_pos (n - 2 * k) (by
        have : (0 : ℝ) < ((n - 2 * k : ℕ) : ℝ) := hn2k_pos
        exact_mod_cast this)).ne'
    field_simp [hspi.ne', hne_n, hne_2n, hne_k, hne_n2k]
  have hpdf : gaussianPDFReal 0 1 t =
      (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi, mul_inv]
  rw [hpdf]
  calc Real.sqrt ((n : ℝ) / 16) *
        ((Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
          (Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n /
            ((n : ℝ) * ((n : ℝ) - 1))) *
          (Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n /
            ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
          (2 : ℝ) ^ (n - 2 * k)) /
        (Stirling.stirlingSeq (n - 2 * k) * Real.sqrt (2 * ((n - 2 * k : ℕ) : ℝ)) *
          (((n - 2 * k : ℕ) : ℝ) / Real.exp 1) ^ (n - 2 * k) *
         (Stirling.stirlingSeq (2 * n) * Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) *
          (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) /
          (2 * (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3))) *
         (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
         (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k /
          ((k : ℝ) * ((k : ℝ) - 1)))))
      = Q1 *
        (Stirling.stirlingSeq n ^ 3 /
          (Stirling.stirlingSeq (n - 2 * k) * Stirling.stirlingSeq (2 * n) *
            Stirling.stirlingSeq k ^ 2)) *
        (Real.sqrt ((n : ℝ) / 16) *
          (Real.sqrt (2 * (n : ℝ)) ^ 3 /
            (Real.sqrt (2 * ((n - 2 * k : ℕ) : ℝ)) * Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) *
              Real.sqrt (2 * (k : ℝ)) ^ 2))) *
        ((((n : ℝ) / Real.exp 1) ^ n) ^ 3 * (2 : ℝ) ^ (n - 2 * k) /
          ((((n - 2 * k : ℕ) : ℝ) / Real.exp 1) ^ (n - 2 * k) *
           (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) *
           (((k : ℝ) / Real.exp 1) ^ k) ^ 2)) := by
        dsimp only [Q1]
        simp only [div_eq_mul_inv, mul_inv, inv_inv]
        ring
    _ = Q1 * ((Real.sqrt Real.pi)⁻¹ * Q2) * ((Real.sqrt 2)⁻¹ * Q3) *
          (Real.exp (-(t ^ 2) / 2) * Q4) := by
        rw [hstirl_cancel, hsqrt_cancel, hpow_cancel]
    _ = (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(t ^ 2) / 2) *
          (Q1 * Q2 * Q3 * Q4) := by ring

/-- Uniform bound `|Q1 - 1| ≤ ε₁` for the rational factor in `local_clt_cherry`. -/
private theorem local_clt_Q1_bound {n k : ℕ} {u ε₁ : ℝ} (hn100 : 100 ≤ n)
    (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 10) (hu_quarter : |u| ≤ 1 / 4)
    (hu_eps : |u| ≤ ε₁ / 20) (hinv_small : (100 : ℝ) / (n : ℝ) ≤ ε₁ / 10)
    (hk_eq : (k : ℝ) = (n : ℝ) / 4 * (1 + u)) :
    |((2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
        ((k : ℝ) * ((k : ℝ) - 1))) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) - 1| ≤
      ε₁ := by
  have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnum_hi : (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
      ((k : ℝ) * ((k : ℝ) - 1)) ≤ (n : ℝ) ^ 6 * (1 + u) ^ 2 := by
    rw [hk_eq]
    have hpos_u : 0 ≤ 1 + u := by have := (abs_le.mp hu_quarter).1; linarith
    have hpos_k1 : 0 ≤ (n : ℝ) / 4 * (1 + u) - 1 := by
      have := (abs_le.mp hu_quarter).1; nlinarith
    calc (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
          ((n : ℝ) / 4 * (1 + u) * ((n : ℝ) / 4 * (1 + u) - 1))
        ≤ (2 * (n : ℝ)) * (2 * (n : ℝ)) * (2 * (n : ℝ)) * (2 * (n : ℝ)) *
          ((n : ℝ) / 4 * (1 + u) * ((n : ℝ) / 4 * (1 + u))) := by
          gcongr <;> linarith
      _ = (n : ℝ) ^ 6 * (1 + u) ^ 2 := by ring
  have hnum_lo : (n : ℝ) ^ 6 * (1 - 10 / (n : ℝ)) * (1 + u) ^ 2 ≤
      (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
        ((k : ℝ) * ((k : ℝ) - 1)) := by
    rw [hk_eq]
    have hu1 : 3 / 4 ≤ 1 + u := by have := (abs_le.mp hu_quarter).1; linarith
    have h2 : (n : ℝ) / 4 * (1 + u) * (1 - 6 / (n : ℝ)) ≤ (n : ℝ) / 4 * (1 + u) - 1 := by
      have hre : (n : ℝ) / 4 * (1 + u) * (1 - 6 / (n : ℝ)) =
          (n : ℝ) / 4 * (1 + u) - 3 / 2 * (1 + u) := by
        field_simp [hn_pos.ne']; ring
      linarith
    have hA : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) ≥
        (2 * (n : ℝ)) ^ 3 * (1 - 3 / (n : ℝ)) := by
      have h1 : (2 * (n : ℝ)) ^ 3 * (1 - 3 / (n : ℝ)) =
          8 * (n : ℝ) ^ 3 - 24 * (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
      have h2 : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) -
          (8 * (n : ℝ) ^ 3 - 24 * (n : ℝ) ^ 2) = 22 * (n : ℝ) - 6 := by ring
      linarith
    have hB : (1 - 3 / (n : ℝ)) * (1 - 6 / (n : ℝ)) ≥ 1 - 10 / (n : ℝ) := by
      have h1 : (1 - 3 / (n : ℝ)) * (1 - 6 / (n : ℝ)) - (1 - 10 / (n : ℝ)) =
          1 / (n : ℝ) + 18 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
      have h2 : 0 ≤ 1 / (n : ℝ) + 18 / (n : ℝ) ^ 2 := by positivity
      linarith
    have h13 : 0 ≤ 1 - 3 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]; linarith
    have h16 : 0 ≤ 1 - 6 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]; linarith
    have h21 : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
    have h22 : 0 ≤ 2 * (n : ℝ) - 2 := by linarith
    have h23 : 0 ≤ 2 * (n : ℝ) - 3 := by linarith
    calc (n : ℝ) ^ 6 * (1 - 10 / (n : ℝ)) * (1 + u) ^ 2
        ≤ (n : ℝ) ^ 6 * ((1 - 3 / (n : ℝ)) * (1 - 6 / (n : ℝ))) * (1 + u) ^ 2 := by
          gcongr
      _ = (2 * (n : ℝ)) * ((2 * (n : ℝ)) ^ 3 * (1 - 3 / (n : ℝ))) *
          ((n : ℝ) / 4 * (1 + u) * ((n : ℝ) / 4 * (1 + u) * (1 - 6 / (n : ℝ)))) := by ring
      _ ≤ (2 * (n : ℝ)) * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3)) *
          ((n : ℝ) / 4 * (1 + u) * ((n : ℝ) / 4 * (1 + u) - 1)) := by
          gcongr
      _ = (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
          ((n : ℝ) / 4 * (1 + u) * ((n : ℝ) / 4 * (1 + u) - 1)) := by ring
  have hden_hi : (n : ℝ) * ((n : ℝ) - 1) *
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) ≤ (n : ℝ) ^ 6 := by
    have h1 : 0 ≤ (n : ℝ) - 1 := by linarith
    have h2 : 0 ≤ (n : ℝ) - 2 := by linarith
    have h3 : 0 ≤ (n : ℝ) - 3 := by linarith
    calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))
        ≤ (n : ℝ) * (n : ℝ) * ((n : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ)) := by gcongr <;> linarith
      _ = (n : ℝ) ^ 6 := by ring
  have hden_lo : (n : ℝ) ^ 6 * (1 - 7 / (n : ℝ)) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    have : (n : ℝ) ^ 6 * (1 - 7 / (n : ℝ)) = (n : ℝ) ^ 6 - 7 * (n : ℝ) ^ 5 := by
      field_simp [hn_pos.ne']
    rw [this]
    have h1 : (n : ℝ) ^ 4 - 7 * (n : ℝ) ^ 3 ≤
        ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      have hpoly : ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) * ((n : ℝ) - 3) -
          ((n : ℝ) ^ 4 - 7 * (n : ℝ) ^ 3) =
          17 * (n : ℝ) * ((n : ℝ) - 1) + 6 := by ring
      have hnn : 0 ≤ 17 * (n : ℝ) * ((n : ℝ) - 1) + 6 := by
        have : 0 ≤ (n : ℝ) - 1 := by linarith
        positivity
      linarith
    calc (n : ℝ) ^ 6 - 7 * (n : ℝ) ^ 5
        = (n : ℝ) ^ 2 * ((n : ℝ) ^ 4 - 7 * (n : ℝ) ^ 3) := by ring
      _ ≤ (n : ℝ) ^ 2 * (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) * ((n : ℝ) - 3)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
          ring
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) *
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    have h1 : 0 < (n : ℝ) - 1 := by linarith
    have h2 : 0 < (n : ℝ) - 2 := by linarith
    have h3 : 0 < (n : ℝ) - 3 := by linarith
    positivity
  have hQ1_hi : ((2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
        ((k : ℝ) * ((k : ℝ) - 1))) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) ≤
      (1 + u) ^ 2 / (1 - 7 / (n : ℝ)) := by
    rw [div_le_div_iff₀ hden_pos (by
      have : 7 / (n : ℝ) ≤ 7 / 100 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn100'
      linarith)]
    calc _ ≤ (n : ℝ) ^ 6 * (1 + u) ^ 2 * (1 - 7 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hnum_hi (by
            have : 7 / (n : ℝ) ≤ 7 / 100 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn100'
            linarith)
      _ = (1 + u) ^ 2 * ((n : ℝ) ^ 6 * (1 - 7 / (n : ℝ))) := by ring
      _ ≤ (1 + u) ^ 2 * _ := mul_le_mul_of_nonneg_left hden_lo (sq_nonneg _)
  have hQ1_lo : (1 - 10 / (n : ℝ)) * (1 + u) ^ 2 ≤
      ((2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
        ((k : ℝ) * ((k : ℝ) - 1))) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) := by
    rw [le_div_iff₀ hden_pos]
    calc (1 - 10 / (n : ℝ)) * (1 + u) ^ 2 * _
        ≤ (1 - 10 / (n : ℝ)) * (1 + u) ^ 2 * (n : ℝ) ^ 6 := by
          have : 10 / (n : ℝ) ≤ 10 / 100 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn100'
          exact mul_le_mul_of_nonneg_left hden_hi (mul_nonneg (by linarith) (sq_nonneg _))
      _ = (n : ℝ) ^ 6 * (1 - 10 / (n : ℝ)) * (1 + u) ^ 2 := by ring
      _ ≤ _ := hnum_lo
  rw [abs_le]
  have hu_b : -ε₁ / 20 ≤ u ∧ u ≤ ε₁ / 20 := by
    have := abs_le.mp hu_eps; constructor <;> linarith
  have h100n : 100 / (n : ℝ) = 100 * (1 / (n : ℝ)) := by ring
  have hn_b : 1 / (n : ℝ) ≤ ε₁ / 1000 := by linarith
  have h10n : 10 / (n : ℝ) = 10 * (1 / (n : ℝ)) := by ring
  have h7n : 7 / (n : ℝ) = 7 * (1 / (n : ℝ)) := by ring
  constructor
  · have h1 : 1 - 10 / (n : ℝ) ≥ 1 - ε₁ / 100 := by linarith
    have h2 : (1 + u) ^ 2 ≥ 1 - ε₁ / 5 := by nlinarith
    nlinarith
  · have h1 : (1 + u) ^ 2 ≤ 1 + ε₁ / 5 := by nlinarith
    have h2 : 1 - 7 / (n : ℝ) ≥ 1 - ε₁ / 100 := by linarith
    have h3 : (1 + u) ^ 2 / (1 - 7 / (n : ℝ)) ≤ 1 + ε₁ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- Ratio bound for `Q2`: if `a, b, c, d ∈ [1 - ε₁/10, 1 + ε₁/10]` and `0 < ε₁ ≤ 1/10`, then
`|a^3 / (b * c * d^2) - 1| ≤ ε₁`. -/
private theorem local_clt_Q2_bound {a b c d ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 10)
    (ha : 1 - ε₁ / 10 ≤ a ∧ a ≤ 1 + ε₁ / 10) (hb : 1 - ε₁ / 10 ≤ b ∧ b ≤ 1 + ε₁ / 10)
    (hc : 1 - ε₁ / 10 ≤ c ∧ c ≤ 1 + ε₁ / 10) (hd : 1 - ε₁ / 10 ≤ d ∧ d ≤ 1 + ε₁ / 10) :
    |a ^ 3 / (b * c * d ^ 2) - 1| ≤ ε₁ := by
  have hnum_hi : a ^ 3 ≤ (1 + ε₁ / 10) ^ 3 := pow_le_pow_left₀ (by linarith) ha.2 3
  have hnum_lo : (1 - ε₁ / 10) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by linarith) ha.1 3
  have hden_hi : b * c * d ^ 2 ≤ (1 + ε₁ / 10) ^ 4 := by
    have h1 : d ^ 2 ≤ (1 + ε₁ / 10) ^ 2 := pow_le_pow_left₀ (by linarith) hd.2 2
    have h2 : b * c ≤ (1 + ε₁ / 10) ^ 2 := by
      calc b * c ≤ (1 + ε₁ / 10) * (1 + ε₁ / 10) :=
            mul_le_mul hb.2 hc.2 (by linarith) (by linarith)
        _ = (1 + ε₁ / 10) ^ 2 := by ring
    calc b * c * d ^ 2 ≤ (1 + ε₁ / 10) ^ 2 * (1 + ε₁ / 10) ^ 2 :=
          mul_le_mul h2 h1 (sq_nonneg d) (sq_nonneg _)
      _ = (1 + ε₁ / 10) ^ 4 := by ring
  have hden_lo : (1 - ε₁ / 10) ^ 4 ≤ b * c * d ^ 2 := by
    have h1 : (1 - ε₁ / 10) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by linarith) hd.1 2
    have h2 : (1 - ε₁ / 10) ^ 2 ≤ b * c := by
      calc (1 - ε₁ / 10) ^ 2 = (1 - ε₁ / 10) * (1 - ε₁ / 10) := by ring
        _ ≤ b * c := mul_le_mul hb.1 hc.1 (by linarith) (by linarith)
    calc (1 - ε₁ / 10) ^ 4 = (1 - ε₁ / 10) ^ 2 * (1 - ε₁ / 10) ^ 2 := by ring
      _ ≤ b * c * d ^ 2 := mul_le_mul h2 h1 (sq_nonneg _) (by linarith [sq_nonneg (1 - ε₁ / 10)])
  have hden_pos : 0 < b * c * d ^ 2 := by
    have : 0 < (1 - ε₁ / 10) ^ 4 := by
      have : 0 < 1 - ε₁ / 10 := by linarith
      positivity
    linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, show -ε₁ + 1 = 1 - ε₁ by ring, le_div_iff₀ hden_pos]
    have hpoly : (1 - ε₁ / 10) ^ 3 - (1 - ε₁) * (1 + ε₁ / 10) ^ 4 =
        ε₁ * (3 / 10 + 37 / 100 * ε₁ + 11 / 200 * ε₁ ^ 2 + 39 / 10000 * ε₁ ^ 3 +
          ε₁ ^ 4 / 10000) := by ring
    have hpos : 0 ≤ ε₁ * (3 / 10 + 37 / 100 * ε₁ + 11 / 200 * ε₁ ^ 2 + 39 / 10000 * ε₁ ^ 3 +
        ε₁ ^ 4 / 10000) := by positivity
    have hle : (1 - ε₁) * (1 + ε₁ / 10) ^ 4 ≤ (1 - ε₁ / 10) ^ 3 := by linarith
    have hmul : (1 - ε₁) * (b * c * d ^ 2) ≤ (1 - ε₁) * (1 + ε₁ / 10) ^ 4 :=
      mul_le_mul_of_nonneg_left hden_hi (by linarith)
    linarith
  · rw [sub_le_iff_le_add, show ε₁ + 1 = 1 + ε₁ by ring, div_le_iff₀ hden_pos]
    have hpoly : (1 + ε₁) * (1 - ε₁ / 10) ^ 4 - (1 + ε₁ / 10) ^ 3 =
        ε₁ * (3 / 10 - 37 / 100 * ε₁ + 11 / 200 * ε₁ ^ 2 - 39 / 10000 * ε₁ ^ 3 +
          ε₁ ^ 4 / 10000) := by ring
    have hpos : 0 ≤ 3 / 10 - 37 / 100 * ε₁ + 11 / 200 * ε₁ ^ 2 - 39 / 10000 * ε₁ ^ 3 +
        ε₁ ^ 4 / 10000 := by
      have h1 : ε₁ ^ 3 ≤ ε₁ ^ 2 := by nlinarith only [hε₁, hε₁_le]
      nlinarith only [hε₁, hε₁_le, h1, sq_nonneg (ε₁ ^ 2)]
    have hle : (1 + ε₁ / 10) ^ 3 ≤ (1 + ε₁) * (1 - ε₁ / 10) ^ 4 := by
      have : 0 ≤ ε₁ * (3 / 10 - 37 / 100 * ε₁ + 11 / 200 * ε₁ ^ 2 - 39 / 10000 * ε₁ ^ 3 +
          ε₁ ^ 4 / 10000) := mul_nonneg hε₁.le hpos
      linarith
    have hmul : (1 + ε₁) * (1 - ε₁ / 10) ^ 4 ≤ (1 + ε₁) * (b * c * d ^ 2) :=
      mul_le_mul_of_nonneg_left hden_lo (by linarith)
    linarith

/-- Exponential remainder bound `|Q4 - 1| ≤ ε₁` for `local_clt_cherry`. -/
private theorem local_clt_Q4_bound {n : ℕ} {t u M ε₁ : ℝ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hε₁_le : ε₁ ≤ 1 / 10) (hu_def : u = t / Real.sqrt (n : ℝ)) (htM : |t| ≤ M)
    (hu_half : |u| ≤ 1 / 2) (hexp_small : 3 * M ^ 3 / Real.sqrt (n : ℝ) ≤ ε₁ / 4) :
    |Real.exp
        (-((n : ℝ) / 2) *
          ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2)) - 1| ≤ ε₁ := by
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let z := -((n : ℝ) / 2) * ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2)
  have hz : |z| ≤ ε₁ / 4 := by
    dsimp only [z]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]
    have hent := abs_entropy_sub_sq_le hu_half
    have hu3 : |u| ^ 3 ≤ M ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 : |u| ≤ M / Real.sqrt (n : ℝ) := by
        rw [hu_def, abs_div, abs_of_pos hsn_pos]
        exact div_le_div_of_nonneg_right htM hsn_pos.le
      have h2 := pow_le_pow_left₀ (abs_nonneg u) h1 3
      rw [div_pow] at h2
      have h3 : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [pow_succ, Real.sq_sqrt hn_pos.le]
      rwa [h3] at h2
    calc (n : ℝ) / 2 * |(1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2|
        ≤ (n : ℝ) / 2 * (6 * |u| ^ 3) := mul_le_mul_of_nonneg_left hent (by positivity)
      _ ≤ (n : ℝ) / 2 * (6 * (M ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)))) := by gcongr
      _ = 3 * M ^ 3 / Real.sqrt (n : ℝ) := by field_simp [hn_pos.ne', hsn_pos.ne']; ring
      _ ≤ ε₁ / 4 := hexp_small
  have hz1 : |z| ≤ 1 / 2 := by linarith
  have hexp_hi : Real.exp z ≤ 1 + 2 * |z| := by
    have h1 : 1 - |z| ≤ Real.exp (-|z|) := by linarith [Real.add_one_le_exp (-|z|)]
    have h2 : Real.exp |z| ≤ (1 - |z|)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos _) (by linarith), ← Real.exp_neg]; exact h1
    have h3 : Real.exp z ≤ Real.exp |z| := Real.exp_le_exp.mpr (le_abs_self z)
    have h4 : (1 - |z|)⁻¹ ≤ 1 + 2 * |z| := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith only [hz1, abs_nonneg z]
    linarith
  have hexp_lo : 1 - 2 * |z| ≤ Real.exp z := by
    have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    linarith [abs_nonneg z, neg_abs_le z]
  change |Real.exp z - 1| ≤ ε₁
  rw [abs_le]; constructor <;> linarith

/-- Uniform local CLT for `uniformProb n (· = k)` on `|t| ≤ M` via Stirling's formula. -/
private theorem local_clt_cherry (M : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |((k : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16)| ≤ M →
      2 ≤ k ∧ 2 * k ≤ n ∧
      |Real.sqrt ((n : ℝ) / 16) * uniformProb n (· = k) -
        gaussianPDFReal 0 1 (((k : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16))| ≤ δ := by
  -- Use `Stirling.tendsto_stirlingSeq_sqrt_pi` to bound each of the 4 normalized factors.
  have hstirl := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  -- Pick `ε₁ ∈ (0, 1/4)` small enough that `|(1 ± ε₁) * ... - 1| ≤ δ`!
  -- Specifically, write `√(n/16) * P[C_n = k] = gaussianPDFReal 0 1 t * Q(n, k)` where
  -- `Q(n, k) = Q_rat * Q_stirl * Q_sqrt * Q_exp` and each of the 4 factors is within `ε₁` of `1`!
  -- Since `gaussianPDFReal 0 1 t ≤ 1`, `|Q - 1| ≤ δ` implies `|√(n/16)*P - φ(t)| ≤ δ`!
  let ε₁ : ℝ := min (1 / 10) (δ / 10)
  have hε₁ : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_le : ε₁ ≤ 1 / 10 := min_le_left _ _
  have hε₁_δ : ε₁ ≤ δ / 10 := min_le_right _ _
  -- Get `N_s` such that for all `m ≥ N_s`, `|stirlingSeq m / √π - 1| ≤ ε₁ / 10`.
  have hstirl_rat : Tendsto (fun m : ℕ => Stirling.stirlingSeq m / Real.sqrt Real.pi)
      atTop (𝓝 1) := by
    simpa [div_self hspi.ne'] using hstirl.div_const (Real.sqrt Real.pi)
  obtain ⟨Ns, hNs⟩ := Filter.eventually_atTop.mp
    (hstirl_rat.eventually (Metric.ball_mem_nhds (1 : ℝ) (by positivity : 0 < ε₁ / 10)))
  -- Pick `N` large enough for all 4 uniform bounds simultaneously.
  have hN_ev : ∀ᶠ n : ℕ in atTop,
      100 ≤ n ∧
      8 * Ns ≤ n ∧
      M / Real.sqrt (n : ℝ) ≤ min (1 / 4) (ε₁ / 20) ∧
      3 * M ^ 3 / Real.sqrt (n : ℝ) ≤ ε₁ / 4 ∧
      (100 : ℝ) / (n : ℝ) ≤ ε₁ / 10 := by
    have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ n : ℕ in atTop, 100 ≤ n := eventually_ge_atTop 100
    have h2 : ∀ᶠ n : ℕ in atTop, 8 * Ns ≤ n := eventually_ge_atTop (8 * Ns)
    have h3 : ∀ᶠ n : ℕ in atTop, M / Real.sqrt (n : ℝ) ≤ min (1 / 4) (ε₁ / 20) :=
      (tendsto_const_nhds.div_atTop hsqrt_top).eventually
        (Iic_mem_nhds (lt_min (by norm_num) (by positivity)))
    have h4 : ∀ᶠ n : ℕ in atTop, 3 * M ^ 3 / Real.sqrt (n : ℝ) ≤ ε₁ / 4 :=
      (tendsto_const_nhds.div_atTop hsqrt_top).eventually (Iic_mem_nhds (by positivity))
    have h5 : ∀ᶠ n : ℕ in atTop, (100 : ℝ) / (n : ℝ) ≤ ε₁ / 10 :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (Iic_mem_nhds (by positivity))
    filter_upwards [h1, h2, h3, h4, h5] with n a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  filter_upwards [hN_ev] with n ⟨hn100, hnNs, hu_small, hexp_small, hinv_small⟩ k hkt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt16 : Real.sqrt ((n : ℝ) / 16) = Real.sqrt (n : ℝ) / 4 := by
    rw [Real.sqrt_div hn_pos.le, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  let t : ℝ := ((k : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16)
  let u : ℝ := t / Real.sqrt (n : ℝ)
  have htM : |t| ≤ M := hkt
  have hu_le : |u| ≤ min (1 / 4) (ε₁ / 20) := by
    dsimp only [u]
    rw [abs_div, abs_of_pos hsn_pos]
    exact (div_le_div_of_nonneg_right htM hsn_pos.le).trans hu_small
  have hu_quarter : |u| ≤ 1 / 4 := hu_le.trans (min_le_left _ _)
  have hu_eps : |u| ≤ ε₁ / 20 := hu_le.trans (min_le_right _ _)
  have hu_half : |u| ≤ 1 / 2 := by linarith
  have hk_eq : (k : ℝ) = (n : ℝ) / 4 * (1 + u) := by
    have h1 : (k : ℝ) - (n : ℝ) / 4 = t * Real.sqrt ((n : ℝ) / 16) :=
      (div_eq_iff (by rw [hsqrt16]; positivity)).mp rfl
    rw [hsqrt16] at h1
    dsimp only [u]
    have hne : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc (k : ℝ) = (n : ℝ) / 4 + t * (Real.sqrt (n : ℝ) / 4) := by linarith
      _ = (n : ℝ) / 4 * (1 + t / Real.sqrt (n : ℝ)) := by
          field_simp [hne]; nlinarith [hsq]
  have hn2k_eq : ((n : ℝ) - 2 * (k : ℝ)) = (n : ℝ) / 2 * (1 - u) := by
    rw [hk_eq]; ring
  have hk_ge_n8 : (n : ℝ) / 8 ≤ (k : ℝ) := by
    have := (abs_le.mp hu_quarter).1
    rw [hk_eq]; nlinarith
  have hn2k_ge_n4 : (n : ℝ) / 4 ≤ (n : ℝ) - 2 * (k : ℝ) := by
    have := (abs_le.mp hu_quarter).2
    rw [hn2k_eq]; nlinarith
  have hk_ge2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      linarith
    exact_mod_cast this
  have h2k_le : 2 * k ≤ n := by
    have : (2 * k : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hk_ge2, h2k_le, ?_⟩
  -- Express `√(n/16) * uniformProb n (· = k)` as `gaussianPDFReal 0 1 t * (Q1 * Q2 * Q3 * Q4)`.
  have hk_Ns : Ns ≤ k := by
    have : (Ns : ℝ) ≤ (k : ℝ) := by
      have : (8 * Ns : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnNs
      linarith
    exact_mod_cast this
  have hn2k_Ns : Ns ≤ n - 2 * k := by
    have : (Ns : ℝ) ≤ ((n - 2 * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2k_le]; push_cast
      have : (8 * Ns : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnNs
      linarith
    exact_mod_cast this
  have hn_Ns : Ns ≤ n := by omega
  have h2n_Ns : Ns ≤ 2 * n := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn2k_pos : (0 : ℝ) < ((n - 2 * k : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2k_le]; push_cast; linarith
  let Q1 : ℝ :=
    ((2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
      ((k : ℝ) * ((k : ℝ) - 1))) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)))
  let Q2 : ℝ :=
    (Stirling.stirlingSeq n / Real.sqrt Real.pi) ^ 3 /
    ((Stirling.stirlingSeq (n - 2 * k) / Real.sqrt Real.pi) *
     (Stirling.stirlingSeq (2 * n) / Real.sqrt Real.pi) *
     (Stirling.stirlingSeq k / Real.sqrt Real.pi) ^ 2)
  let Q3 : ℝ := (Real.sqrt (1 - u) * (1 + u))⁻¹
  let Q4 : ℝ := Real.exp
    (-((n : ℝ) / 2) * ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2))
  have hfactor_eq : Real.sqrt ((n : ℝ) / 16) * uniformProb n (· = k) =
      gaussianPDFReal 0 1 t * (Q1 * Q2 * Q3 * Q4) :=
    local_clt_factor_eq hn100 hk_ge2 h2k_le hn2k_pos rfl hu_quarter hk_eq hn2k_eq
  -- Now bound `|Qi - 1| ≤ ε₁` for each `i = 1, 2, 3, 4`!
  have hQ1 : |Q1 - 1| ≤ ε₁ :=
    local_clt_Q1_bound hn100 hε₁ hε₁_le hu_quarter hu_eps hinv_small hk_eq
  have hQ2 : |Q2 - 1| ≤ ε₁ := by
    have hbound : ∀ m : ℕ, Ns ≤ m →
        1 - ε₁ / 10 ≤ Stirling.stirlingSeq m / Real.sqrt Real.pi ∧
        Stirling.stirlingSeq m / Real.sqrt Real.pi ≤ 1 + ε₁ / 10 := by
      intro m hm
      have h := hNs m hm
      rw [Real.dist_eq, abs_lt] at h
      exact ⟨by linarith, by linarith⟩
    exact local_clt_Q2_bound hε₁ hε₁_le (hbound n hn_Ns) (hbound (n - 2 * k) hn2k_Ns)
      (hbound (2 * n) h2n_Ns) (hbound k hk_Ns)
  have hQ3 : |Q3 - 1| ≤ ε₁ := by
    dsimp only [Q3]
    have hu_b := abs_le.mp hu_eps
    have h1u : 1 - ε₁ / 20 ≤ 1 - u ∧ 1 - u ≤ 1 + ε₁ / 20 := ⟨by linarith, by linarith⟩
    have h2u : 1 - ε₁ / 20 ≤ 1 + u ∧ 1 + u ≤ 1 + ε₁ / 20 := ⟨by linarith, by linarith⟩
    have hsq_lo : 1 - ε₁ / 20 ≤ Real.sqrt (1 - u) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - ε₁ / 20)]
      apply Real.sqrt_le_sqrt; nlinarith only [hε₁, hε₁_le, h1u.1]
    have hsq_hi : Real.sqrt (1 - u) ≤ 1 + ε₁ / 20 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + ε₁ / 20)]
      apply Real.sqrt_le_sqrt; nlinarith only [hε₁, hε₁_le, h1u.2]
    have hprod_lo : 1 - ε₁ / 5 ≤ Real.sqrt (1 - u) * (1 + u) := by
      nlinarith only [hε₁, hε₁_le, hsq_lo, h2u.1]
    have hprod_hi : Real.sqrt (1 - u) * (1 + u) ≤ 1 + ε₁ / 5 := by
      nlinarith only [hε₁, hε₁_le, hsq_hi, h2u.2, hsq_lo, h2u.1]
    have hprod_pos : 0 < Real.sqrt (1 - u) * (1 + u) := by linarith
    rw [abs_le, inv_eq_one_div]
    constructor
    · rw [le_sub_iff_add_le, show -ε₁ + 1 = 1 - ε₁ by ring, le_div_iff₀ hprod_pos]
      nlinarith only [hε₁, hε₁_le, hprod_hi]
    · rw [sub_le_iff_le_add, show ε₁ + 1 = 1 + ε₁ by ring, div_le_iff₀ hprod_pos]
      nlinarith only [hε₁, hε₁_le, hprod_lo]
  have hQ4 : |Q4 - 1| ≤ ε₁ :=
    local_clt_Q4_bound hn_pos hε₁_le rfl htM hu_half hexp_small
  -- Finally, combine `|Qi - 1| ≤ ε₁ ≤ min (1/10) (δ/10)` to get `|Q1*Q2*Q3*Q4 - 1| ≤ δ`!
  have hprod_err : |Q1 * Q2 * Q3 * Q4 - 1| ≤ δ := by
    have h1 := abs_le.mp hQ1
    have h2 := abs_le.mp hQ2
    have h3 := abs_le.mp hQ3
    have h4 := abs_le.mp hQ4
    have hhi : Q1 * Q2 * Q3 * Q4 ≤ (1 + ε₁) ^ 4 := by
      have h12 : Q1 * Q2 ≤ (1 + ε₁) ^ 2 := by nlinarith only [hε₁, hε₁_le, h1.1, h1.2, h2.1, h2.2]
      have h34 : Q3 * Q4 ≤ (1 + ε₁) ^ 2 := by nlinarith only [hε₁, hε₁_le, h3.1, h3.2, h4.1, h4.2]
      have h34_nn : 0 ≤ Q3 * Q4 := by nlinarith only [hε₁, hε₁_le, h3.1, h4.1]
      calc Q1 * Q2 * Q3 * Q4 = (Q1 * Q2) * (Q3 * Q4) := by ring
        _ ≤ (1 + ε₁) ^ 2 * (1 + ε₁) ^ 2 := mul_le_mul h12 h34 h34_nn (sq_nonneg _)
        _ = (1 + ε₁) ^ 4 := by ring
    have hlo : (1 - ε₁) ^ 4 ≤ Q1 * Q2 * Q3 * Q4 := by
      have h12 : (1 - ε₁) ^ 2 ≤ Q1 * Q2 := by nlinarith only [hε₁, hε₁_le, h1.1, h2.1]
      have h34 : (1 - ε₁) ^ 2 ≤ Q3 * Q4 := by nlinarith only [hε₁, hε₁_le, h3.1, h4.1]
      have h12_nn : 0 ≤ Q1 * Q2 := by nlinarith only [hε₁, hε₁_le, h1.1, h2.1]
      calc (1 - ε₁) ^ 4 = (1 - ε₁) ^ 2 * (1 - ε₁) ^ 2 := by ring
        _ ≤ (Q1 * Q2) * (Q3 * Q4) := mul_le_mul h12 h34 (sq_nonneg _) h12_nn
        _ = Q1 * Q2 * Q3 * Q4 := by ring
    have hpow_hi : (1 + ε₁) ^ 4 ≤ 1 + 10 * ε₁ := by
      have h1 : ε₁ ^ 2 ≤ ε₁ / 10 := by nlinarith only [hε₁, hε₁_le]
      have h2 : ε₁ ^ 3 ≤ ε₁ / 100 := by nlinarith only [hε₁, hε₁_le, h1]
      have h3 : ε₁ ^ 4 ≤ ε₁ / 1000 := by nlinarith only [hε₁, hε₁_le, h2]
      linarith [show (1 + ε₁) ^ 4 = 1 + 4 * ε₁ + 6 * ε₁ ^ 2 + 4 * ε₁ ^ 3 + ε₁ ^ 4 by ring]
    have hpow_lo : 1 - 10 * ε₁ ≤ (1 - ε₁) ^ 4 := by
      have h1 : ε₁ ^ 2 ≤ ε₁ / 10 := by nlinarith only [hε₁, hε₁_le]
      have h2 : ε₁ ^ 3 ≤ ε₁ / 100 := by nlinarith only [hε₁, hε₁_le, h1]
      have h3 : 0 ≤ ε₁ ^ 4 := by positivity
      linarith [sq_nonneg ε₁,
        show (1 - ε₁) ^ 4 = 1 - 4 * ε₁ + 6 * ε₁ ^ 2 - 4 * ε₁ ^ 3 + ε₁ ^ 4 by ring]
    rw [abs_le]; constructor <;> linarith
  rw [hfactor_eq]
  have hpdf_le1 : gaussianPDFReal 0 1 t ≤ 1 := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
    have hexp : Real.exp (-(t ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg t])
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)
        ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
  calc |gaussianPDFReal 0 1 t * (Q1 * Q2 * Q3 * Q4) - gaussianPDFReal 0 1 t|
      = |gaussianPDFReal 0 1 t * (Q1 * Q2 * Q3 * Q4 - 1)| := by ring_nf
    _ = gaussianPDFReal 0 1 t * |Q1 * Q2 * Q3 * Q4 - 1| := by rw [abs_mul, abs_of_nonneg hpdf_nn]
    _ ≤ 1 * δ := mul_le_mul hpdf_le1 hprod_err (abs_nonneg _) zero_le_one
    _ = δ := one_mul δ

private theorem gaussianPDFReal_abs_le_one (s : ℝ) : |gaussianPDFReal 0 1 s| ≤ 1 := by
  rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 s)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
  have hexp : Real.exp (-(s ^ 2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2)
      ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

private theorem cdf_gaussianReal_sub_eq_integral {a b : ℝ} (hab : a ≤ b) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a =
      ∫ t in a..b, gaussianPDFReal 0 1 t := by
  rw [cdf_eq_real, cdf_eq_real, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun t _ =>
      gaussianPDFReal_nonneg 0 1 t),
    ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun t _ =>
      gaussianPDFReal_nonneg 0 1 t),
    intervalIntegral.integral_of_le hab]
  have hint : MeasureTheory.Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have hsplit : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
    ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h
      by_cases h1 : t ≤ a
      · exact Or.inl h1
      · exact Or.inr ⟨by linarith, h⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]; intro t h1 h2
    simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2; linarith
  rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    hint.integrableOn hint.integrableOn]
  ring

/-- Riemann-sum + local CLT bound on the middle interval `[-M, x]`. -/
private theorem mid_sum_approx {x M ε δ : ℝ} {n : ℕ} (hε : 0 < ε) (hδ : 0 < δ)
    (hMx : |x| + 2 ≤ M) (hδ_def : δ = ε / (8 * (x + M + 1))) (hn100 : 100 ≤ n)
    (hclt_n : ∀ k : ℕ, |((k : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16)| ≤ M →
      2 ≤ k ∧ 2 * k ≤ n ∧
      |Real.sqrt ((n : ℝ) / 16) * uniformProb n (· = k) -
        gaussianPDFReal 0 1 (((k : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16))| ≤ δ)
    (hstep_small : (1 / Real.sqrt ((n : ℝ) / 16)) * (x + M + 4) < ε / 8)
    (hM_le_n8 : M * Real.sqrt ((n : ℝ) / 16) ≤ (n : ℝ) / 8) :
    |uniformProb n (fun c => -M ≤ ((c : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16) ∧
        ((c : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16) ≤ x) -
      ∫ t in (-M)..x, gaussianPDFReal 0 1 t| < ε / 2 := by
  classical
  have hn4 : 4 ≤ n := by omega
  have hMx_le : -M ≤ x := by linarith [(abs_le.mp (le_refl |x|)).1]
  have hsn : 0 < Real.sqrt ((n : ℝ) / 16) := Real.sqrt_pos.mpr (by positivity)
  let h : ℝ := 1 / Real.sqrt ((n : ℝ) / 16)
  have hh_pos : 0 < h := by positivity
  have hh_lt1 : h < 1 := by
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have : 1 < Real.sqrt ((n : ℝ) / 16) := by rw [Real.lt_sqrt zero_le_one]; linarith
    exact (div_lt_one hsn).mpr this
  let tOf : ℕ → ℝ := fun k => ((k : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16)
  let S := (range (n.choose 2 + 1)).filter fun c => -M ≤ tOf c ∧ tOf c ≤ x
  rw [uniformProb_eq_sum_filter n hn4]
  change |∑ k ∈ S, uniformProb n (· = k) - ∫ t in (-M)..x, gaussianPDFReal 0 1 t| < ε / 2
  let a : ℕ := Nat.ceil ((n : ℝ) / 4 - M * Real.sqrt ((n : ℝ) / 16))
  let b : ℕ := Nat.floor ((n : ℝ) / 4 + x * Real.sqrt ((n : ℝ) / 16))
  have hS_eq : S = Icc a b := by
    ext k
    simp only [S, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨_, h1, h2⟩
      have h1' : (n : ℝ) / 4 - M * Real.sqrt ((n : ℝ) / 16) ≤ (k : ℝ) := by
        have := (le_div_iff₀ hsn).mp h1; linarith
      have h2' : (k : ℝ) ≤ (n : ℝ) / 4 + x * Real.sqrt ((n : ℝ) / 16) := by
        have := (div_le_iff₀ hsn).mp h2; linarith
      exact ⟨Nat.ceil_le.mpr h1', Nat.le_floor h2'⟩
    · rintro ⟨ha, hb⟩
      have h1' : (n : ℝ) / 4 - M * Real.sqrt ((n : ℝ) / 16) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ha)
      have h2' : (k : ℝ) ≤ (n : ℝ) / 4 + x * Real.sqrt ((n : ℝ) / 16) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hpos_rhs : 0 ≤ (n : ℝ) / 4 + x * Real.sqrt ((n : ℝ) / 16) := by
          have : -M * Real.sqrt ((n : ℝ) / 16) ≤ x * Real.sqrt ((n : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right hMx_le hsn.le
          linarith
        exact (by exact_mod_cast hb : (k : ℝ) ≤ (b : ℝ)).trans (Nat.floor_le hpos_rhs)
      have h1 : -M ≤ tOf k := (le_div_iff₀ hsn).mpr (by linarith)
      have h2 : tOf k ≤ x := (div_le_iff₀ hsn).mpr (by linarith)
      have hkM : |tOf k| ≤ M := abs_le.mpr ⟨h1, by linarith [(abs_le.mp (le_refl |x|)).2]⟩
      have h2k := (hclt_n k hkM).2.1
      have hle_c2 : k < n.choose 2 + 1 := by
        rw [Nat.choose_two_right]
        have : 2 * n ≤ n * (n - 1) := by
          cases n with
          | zero => omega
          | succ m => simp only [Nat.add_sub_cancel]; nlinarith
        have : n ≤ n * (n - 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        omega
      exact ⟨hle_c2, h1, h2⟩
  rw [hS_eq]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha_nonneg : 0 ≤ (n : ℝ) / 4 - M * Real.sqrt ((n : ℝ) / 16) := by linarith
  have hb_nonneg : 0 ≤ (n : ℝ) / 4 + x * Real.sqrt ((n : ℝ) / 16) := by
    have := mul_le_mul_of_nonneg_right hMx_le hsn.le; linarith
  have ha_lt : (a : ℝ) < (n : ℝ) / 4 - M * Real.sqrt ((n : ℝ) / 16) + 1 :=
    Nat.ceil_lt_add_one ha_nonneg
  have ha_ge : (n : ℝ) / 4 - M * Real.sqrt ((n : ℝ) / 16) ≤ (a : ℝ) := Nat.le_ceil _
  have hb_le : (b : ℝ) ≤ (n : ℝ) / 4 + x * Real.sqrt ((n : ℝ) / 16) := Nat.floor_le hb_nonneg
  have hb_gt : (n : ℝ) / 4 + x * Real.sqrt ((n : ℝ) / 16) - 1 < (b : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) / 4 + x * Real.sqrt ((n : ℝ) / 16))]
  have hab_le : a ≤ b + 1 := by
    have hab_real : (a : ℝ) < (b : ℝ) + 2 := by
      have h1 : (x + M) * Real.sqrt ((n : ℝ) / 16) ≥ 2 * Real.sqrt ((n : ℝ) / 16) := by
        have : 2 ≤ x + M := by linarith [(abs_le.mp (le_refl |x|)).1]
        nlinarith
      have : 1 < Real.sqrt ((n : ℝ) / 16) := by
        have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        rw [Real.lt_sqrt zero_le_one]; linarith
      linarith
    have : a < b + 2 := by exact_mod_cast hab_real
    omega
  have hcard_le : ((Icc a b).card : ℝ) * h ≤ x + M + 1 := by
    have hcard_nat : (Icc a b).card = b + 1 - a := Nat.card_Icc a b
    rw [hcard_nat, Nat.cast_sub hab_le, Nat.cast_add, Nat.cast_one]
    have hdiff : (b : ℝ) + 1 - (a : ℝ) ≤ (x + M) * Real.sqrt ((n : ℝ) / 16) + 1 := by linarith
    calc ((b : ℝ) + 1 - (a : ℝ)) * h
        ≤ ((x + M) * Real.sqrt ((n : ℝ) / 16) + 1) * h :=
          mul_le_mul_of_nonneg_right hdiff hh_pos.le
      _ = x + M + h := by dsimp only [h]; field_simp [hsn.ne']
      _ ≤ x + M + 1 := by linarith
  have herr_clt : |∑ k ∈ Icc a b, uniformProb n (· = k) -
      ∑ k ∈ Icc a b, h * gaussianPDFReal 0 1 (tOf k)| ≤ (x + M + 1) * δ := by
    rw [← sum_sub_distrib]
    calc |∑ k ∈ Icc a b, (uniformProb n (· = k) - h * gaussianPDFReal 0 1 (tOf k))|
        ≤ ∑ k ∈ Icc a b, |uniformProb n (· = k) - h * gaussianPDFReal 0 1 (tOf k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Icc a b, h * δ := by
          apply sum_le_sum
          intro k hk
          have hkS : k ∈ S := hS_eq ▸ hk
          have h1 := (mem_filter.mp hkS).2.1
          have h2 := (mem_filter.mp hkS).2.2
          have hkM : |tOf k| ≤ M := abs_le.mpr ⟨h1, by linarith [(abs_le.mp (le_refl |x|)).2]⟩
          have hclt_k := (hclt_n k hkM).2.2
          have hre : uniformProb n (· = k) - h * gaussianPDFReal 0 1 (tOf k) =
              h * (Real.sqrt ((n : ℝ) / 16) * uniformProb n (· = k) -
                gaussianPDFReal 0 1 (tOf k)) := by
            dsimp only [h]; field_simp [hsn.ne']
          rw [hre, abs_mul, abs_of_pos hh_pos]
          exact mul_le_mul_of_nonneg_left hclt_k hh_pos.le
      _ = ((Icc a b).card : ℝ) * h * δ := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (x + M + 1) * δ := mul_le_mul_of_nonneg_right hcard_le hδ.le
  have htOf_succ : ∀ k : ℕ, tOf (k + 1) = tOf k + h := by
    intro k; dsimp only [tOf, h]; push_cast; field_simp [hsn.ne']; ring
  have hsum_int : ∑ k ∈ Icc a b, ∫ s in tOf k..tOf (k + 1), gaussianPDFReal 0 1 s =
      ∫ s in tOf a..tOf (b + 1), gaussianPDFReal 0 1 s := by
    have hre : ∑ k ∈ Icc a b, ∫ s in tOf k..tOf (k + 1), gaussianPDFReal 0 1 s =
        ∑ j ∈ range (b + 1 - a), ∫ s in tOf (a + j)..tOf (a + (j + 1)),
          gaussianPDFReal 0 1 s := by
      apply Finset.sum_nbij (fun k => k - a)
      · intro k hk; exact mem_range.mpr (by have := mem_Icc.mp hk; omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        dsimp at heq; have := mem_Icc.mp hk₁; have := mem_Icc.mp hk₂; omega
      · intro j hj; have := mem_range.mp hj
        exact ⟨a + j, mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
      · intro k hk; have := mem_Icc.mp hk
        rw [Nat.add_sub_cancel' this.1, show a + (k - a + 1) = k + 1 by omega]
    rw [hre]
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := gaussianPDFReal 0 1) (a := fun j => tOf (a + j)) (n := b + 1 - a)
      (fun j _ => (integrable_gaussianPDFReal 0 1).intervalIntegrable)
    rw [Nat.add_zero, Nat.add_sub_cancel' hab_le] at h
    exact h
  have herr_riem : |∑ k ∈ Icc a b, h * gaussianPDFReal 0 1 (tOf k) -
      (∫ s in tOf a..tOf (b + 1), gaussianPDFReal 0 1 s)| ≤ (x + M + 1) * h := by
    rw [← hsum_int, ← sum_sub_distrib]
    calc |∑ k ∈ Icc a b, (h * gaussianPDFReal 0 1 (tOf k) -
            ∫ s in tOf k..tOf (k + 1), gaussianPDFReal 0 1 s)|
        ≤ ∑ k ∈ Icc a b, |h * gaussianPDFReal 0 1 (tOf k) -
            ∫ s in tOf k..tOf (k + 1), gaussianPDFReal 0 1 s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Icc a b, h ^ 2 := by
          apply sum_le_sum
          intro k _
          have hconst : h * gaussianPDFReal 0 1 (tOf k) =
              ∫ _s in tOf k..tOf (k + 1), gaussianPDFReal 0 1 (tOf k) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, htOf_succ]; ring
          rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
            (integrable_gaussianPDFReal 0 1).intervalIntegrable]
          have hle : tOf k ≤ tOf (k + 1) := by rw [htOf_succ]; linarith
          calc |∫ s in tOf k..tOf (k + 1),
                  (gaussianPDFReal 0 1 (tOf k) - gaussianPDFReal 0 1 s)|
              ≤ ∫ s in tOf k..tOf (k + 1),
                  |gaussianPDFReal 0 1 (tOf k) - gaussianPDFReal 0 1 s| :=
                intervalIntegral.abs_integral_le_integral_abs hle
            _ ≤ ∫ _s in tOf k..tOf (k + 1), h := by
                apply intervalIntegral.integral_mono_on hle
                · have hcont : Continuous (gaussianPDFReal 0 1) := by
                    unfold gaussianPDFReal; fun_prop
                  exact (continuous_const.sub hcont).abs.intervalIntegrable _ _
                · exact intervalIntegrable_const
                · intro s hs
                  calc |gaussianPDFReal 0 1 (tOf k) - gaussianPDFReal 0 1 s|
                      ≤ |tOf k - s| := abs_gaussianPDFReal_sub_le _ _
                    _ ≤ h := by
                        rw [abs_le, htOf_succ] at *
                        constructor <;> linarith [hs.1, hs.2]
            _ = h ^ 2 := by
                rw [intervalIntegral.integral_const, smul_eq_mul, htOf_succ]; ring
      _ = ((Icc a b).card : ℝ) * h * h := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (x + M + 1) * h := mul_le_mul_of_nonneg_right hcard_le hh_pos.le
  have ht_a_err : |tOf a - (-M)| ≤ h := by
    have h1 : -M ≤ tOf a := (le_div_iff₀ hsn).mpr (by linarith)
    have h2 : tOf a ≤ -M + h := by
      dsimp only [tOf, h]; rw [div_le_iff₀ hsn]; field_simp [hsn.ne']; linarith
    rw [abs_le]; constructor <;> linarith
  have ht_b_err : |tOf (b + 1) - x| ≤ h := by
    have h1 : x ≤ tOf (b + 1) := by
      dsimp only [tOf]; rw [le_div_iff₀ hsn]; push_cast; linarith
    have h2 : tOf (b + 1) ≤ x + h := by
      rw [htOf_succ]; have : tOf b ≤ x := (div_le_iff₀ hsn).mpr (by linarith); linarith
    rw [abs_le]; constructor <;> linarith
  have herr_end : |(∫ s in tOf a..tOf (b + 1), gaussianPDFReal 0 1 s) -
      (∫ s in (-M)..x, gaussianPDFReal 0 1 s)| ≤ 2 * h := by
    have h1 : ∫ s in (-M)..x, gaussianPDFReal 0 1 s =
        (∫ s in (-M)..tOf a, gaussianPDFReal 0 1 s) +
        (∫ s in tOf a..tOf (b + 1), gaussianPDFReal 0 1 s) +
        (∫ s in tOf (b + 1)..x, gaussianPDFReal 0 1 s) := by
      have hint := fun p q => (integrable_gaussianPDFReal 0 1).intervalIntegrable (a := p) (b := q)
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have hre : (∫ s in tOf a..tOf (b + 1), gaussianPDFReal 0 1 s) -
        (∫ s in (-M)..x, gaussianPDFReal 0 1 s) =
        -(∫ s in (-M)..tOf a, gaussianPDFReal 0 1 s) -
        (∫ s in tOf (b + 1)..x, gaussianPDFReal 0 1 s) := by rw [h1]; ring
    rw [hre]
    have hb1 : |∫ s in (-M)..tOf a, gaussianPDFReal 0 1 s| ≤ 1 * |tOf a - (-M)| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (f := gaussianPDFReal 0 1) (a := -M) (b := tOf a)
        fun s _ => by rw [Real.norm_eq_abs]; exact gaussianPDFReal_abs_le_one s
      rwa [Real.norm_eq_abs] at h
    have hb2 : |∫ s in tOf (b + 1)..x, gaussianPDFReal 0 1 s| ≤ 1 * |x - tOf (b + 1)| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (f := gaussianPDFReal 0 1) (a := tOf (b + 1)) (b := x)
        fun s _ => by rw [Real.norm_eq_abs]; exact gaussianPDFReal_abs_le_one s
      rwa [Real.norm_eq_abs] at h
    rw [abs_sub_comm x (tOf (b + 1))] at hb2
    have htri : |-(∫ s in (-M)..tOf a, gaussianPDFReal 0 1 s) -
        (∫ s in tOf (b + 1)..x, gaussianPDFReal 0 1 s)| ≤
        |∫ s in (-M)..tOf a, gaussianPDFReal 0 1 s| +
        |∫ s in tOf (b + 1)..x, gaussianPDFReal 0 1 s| := by
      calc _ ≤ |-(∫ s in (-M)..tOf a, gaussianPDFReal 0 1 s)| +
              |∫ s in tOf (b + 1)..x, gaussianPDFReal 0 1 s| := abs_sub _ _
        _ = _ := by rw [abs_neg]
    linarith
  have hδ_bound : (x + M + 1) * δ = ε / 8 := by
    rw [hδ_def]
    have hpos : (x + M + 1) ≠ 0 := by linarith
    field_simp [hpos]
  have hh_bound : (x + M + 1) * h + 2 * h < ε / 8 := by
    have : (x + M + 1) * h + 2 * h ≤ h * (x + M + 4) := by nlinarith
    linarith
  set A1 := ∑ k ∈ Icc a b, uniformProb n (· = k)
  set A2 := ∑ k ∈ Icc a b, h * gaussianPDFReal 0 1 (tOf k)
  set A3 := ∫ s in tOf a..tOf (b + 1), gaussianPDFReal 0 1 s
  set A4 := ∫ s in (-M)..x, gaussianPDFReal 0 1 s
  have hre : A1 - A4 = ((A1 - A2) + (A2 - A3)) + (A3 - A4) := by ring
  have htri : |A1 - A4| ≤ |A1 - A2| + |A2 - A3| + |A3 - A4| := by
    rw [hre]
    linarith [abs_add_le ((A1 - A2) + (A2 - A3)) (A3 - A4), abs_add_le (A1 - A2) (A2 - A3)]
  linarith

end CherryDistributionComplete

/-- **Normal limit of the cherry count** (McKenzie and Steel 2000, Corollary 5): under the uniform
model, `(C_n - n / 4) / √(n / 16)` converges in distribution to the standard normal law, that is,
for every real `x` the probability that it is at most `x` tends to the standard normal
distribution function at `x`.

Source: McKenzie and Steel (2000), Corollary 5. -/
public theorem tendsto_uniformProb_normalized_cherryCount (x : ℝ) :
    Tendsto (fun n : ℕ =>
        uniformProb n (fun c => ((c : ℝ) - n / 4) / Real.sqrt (n / 16) ≤ x))
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose `M > max |x| 2` so both the Gaussian lower tail `cdf (-M)` and
  -- the Chebyshev tail `2 / (M - 1)^2` are `< ε / 4`.
  have hcdf_bot : Tendsto (fun M : ℝ => cdf (gaussianReal 0 1) (-M)) atTop (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot
  have hM_ev : ∀ᶠ M : ℝ in atTop,
      |x| + 2 ≤ M ∧
      cdf (gaussianReal 0 1) (-M) < ε / 4 ∧
      2 / (M - 1) ^ 2 < ε / 4 := by
    have h1 : ∀ᶠ M : ℝ in atTop, |x| + 2 ≤ M := eventually_ge_atTop (|x| + 2)
    have h2 : ∀ᶠ M : ℝ in atTop, cdf (gaussianReal 0 1) (-M) < ε / 4 :=
      hcdf_bot.eventually (gt_mem_nhds (by linarith))
    have h3 : ∀ᶠ M : ℝ in atTop, 2 / (M - 1) ^ 2 < ε / 4 := by
      have hsq : Tendsto (fun M : ℝ => (M - 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_id.atTop_add tendsto_const_nhds)
      exact (tendsto_const_nhds.div_atTop hsq).eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3] with M a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨M, hMx, hcdf_M, hcheb_M⟩ := hM_ev.exists
  have hMx_le : -M ≤ x := by linarith [(abs_le.mp (le_refl |x|)).1]
  have hlen_pos : 0 < x - (-M) := by linarith [(abs_le.mp (le_refl |x|)).1]
  -- Step 2: Express `cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (-M)` as an integral.
  have hcdf_diff : cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (-M) =
      ∫ t in (-M)..x, gaussianPDFReal 0 1 t :=
    cdf_gaussianReal_sub_eq_integral hMx_le
  -- Step 3: Pick `δ > 0` for the local CLT so `(x + M + 1) * δ = ε / 8`.
  let δ : ℝ := ε / (8 * (x + M + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hclt := local_clt_cherry M δ hδ
  -- Step 4: Combine Chebyshev tail + local CLT + Riemann sum for large `n`.
  have hcomb : ∀ᶠ n : ℕ in atTop,
      100 ≤ n ∧
      (∀ k : ℕ, |((k : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16)| ≤ M →
        2 ≤ k ∧ 2 * k ≤ n ∧
        |Real.sqrt ((n : ℝ) / 16) * uniformProb n (· = k) -
          gaussianPDFReal 0 1 (((k : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16))| ≤ δ) ∧
      (1 / Real.sqrt ((n : ℝ) / 16)) * (x + M + 4) < ε / 8 ∧
      M * Real.sqrt ((n : ℝ) / 16) ≤ (n : ℝ) / 8 ∧
      cherryVariance n / ((n : ℝ) / 16) ≤ 2 := by
    have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / 16)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
    have h1 : ∀ᶠ n : ℕ in atTop, 100 ≤ n := eventually_ge_atTop 100
    have h3 : ∀ᶠ n : ℕ in atTop, (1 / Real.sqrt ((n : ℝ) / 16)) * (x + M + 4) < ε / 8 := by
      have ht : Tendsto (fun n : ℕ => (x + M + 4) / Real.sqrt ((n : ℝ) / 16)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      filter_upwards [ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))] with n hn
      rwa [one_div_mul_eq_div]
    have h4 : ∀ᶠ n : ℕ in atTop, M * Real.sqrt ((n : ℝ) / 16) ≤ (n : ℝ) / 8 := by
      have hsqrt_n : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [hsqrt_n.eventually_ge_atTop (2 * M), eventually_ge_atTop 1] with n hnM hn1
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hsq16 : Real.sqrt ((n : ℝ) / 16) = Real.sqrt (n : ℝ) / 4 := by
        rw [Real.sqrt_div hn_pos, show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      rw [hsq16]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have h5 : ∀ᶠ n : ℕ in atTop, cherryVariance n / ((n : ℝ) / 16) ≤ 2 := by
      filter_upwards [eventually_ge_atTop 16] with n hn
      rw [cherryVariance_eq n (by omega)]
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) / 16)]
      have hden_pos : 0 < 2 * (2 * (n : ℝ) - 5) ^ 2 * (2 * (n : ℝ) - 7) := by nlinarith
      rw [div_le_iff₀ hden_pos]
      nlinarith
    filter_upwards [h1, hclt, h3, h4, h5] with n a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcomb
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn100, hclt_n, hstep_small, hM_le_n8, hvar_le⟩ := hN n hn
  rw [Real.dist_eq]
  have hn4 : 4 ≤ n := by omega
  have hsn : 0 < Real.sqrt ((n : ℝ) / 16) := Real.sqrt_pos.mpr (by positivity)
  let h : ℝ := 1 / Real.sqrt ((n : ℝ) / 16)
  have hh_pos : 0 < h := by positivity
  have hh_lt1 : h < 1 := by
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have : 1 < Real.sqrt ((n : ℝ) / 16) := by
      rw [Real.lt_sqrt zero_le_one]; linarith
    exact (div_lt_one hsn).mpr this
  let tOf : ℕ → ℝ := fun k => ((k : ℝ) - (n : ℝ) / 4) / Real.sqrt ((n : ℝ) / 16)
  -- Split `uniformProb n (tOf c ≤ x)` into lower tail `tOf c < -M` and middle `-M ≤ tOf c ≤ x`.
  have hsplit_prob : uniformProb n (fun c => tOf c ≤ x) =
      uniformProb n (fun c => tOf c < -M) +
      uniformProb n (fun c => -M ≤ tOf c ∧ tOf c ≤ x) := by
    rw [uniformProb_eq_sum_filter n hn4, uniformProb_eq_sum_filter n hn4,
      uniformProb_eq_sum_filter n hn4, ← sum_union (by
        rw [Finset.disjoint_left]; intro k h1 h2
        have a1 := (mem_filter.mp h1).2
        have a2 := (mem_filter.mp h2).2
        linarith)]
    congr 1; ext k; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hk, hle⟩
      by_cases hlt : tOf k < -M
      · exact Or.inl ⟨hk, hlt⟩
      · exact Or.inr ⟨hk, not_lt.mp hlt, hle⟩
    · rintro (⟨hk, hlt⟩ | ⟨hk, _, hle⟩)
      · exact ⟨hk, by linarith⟩
      · exact ⟨hk, hle⟩
  -- Bound the lower tail `uniformProb n (tOf c < -M)` by Chebyshev!
  have htail_bound : uniformProb n (fun c => tOf c < -M) < ε / 4 := by
    have hsub : uniformProb n (fun c => tOf c < -M) ≤
        uniformProb n (fun c => (M - 1) * Real.sqrt ((n : ℝ) / 16) ≤ |(c : ℝ) - cherryMean n|) := by
      rw [uniformProb_eq_sum_filter n hn4, uniformProb_eq_sum_filter n hn4]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨hkr, hlt⟩ := mem_filter.mp hk
        refine mem_filter.mpr ⟨hkr, ?_⟩
        have h1 : (k : ℝ) - (n : ℝ) / 4 < -M * Real.sqrt ((n : ℝ) / 16) :=
          (div_lt_iff₀ hsn).mp hlt
        have h2 : cherryMean n - (k : ℝ) ≥ (M - 1) * Real.sqrt ((n : ℝ) / 16) := by
          have : (n : ℝ) / 4 - (k : ℝ) > M * Real.sqrt ((n : ℝ) / 16) := by linarith
          -- Also `cherryMean n ≥ n / 4`!
          have hmean_ge : (n : ℝ) / 4 ≤ cherryMean n := by
            rw [cherryMean_eq n hn4]
            have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
            rw [div_le_div_iff₀ (by norm_num) (by linarith)]
            nlinarith
          nlinarith
        have h3 : -((k : ℝ) - cherryMean n) ≤ |(k : ℝ) - cherryMean n| := neg_le_abs _
        linarith
      · intro _ _ _; exact uniformProb_nonneg n _
    have hcheb := chebyshev_cherry n hn4 (a := (M - 1) * Real.sqrt ((n : ℝ) / 16))
      (mul_pos (by linarith [abs_nonneg x]) hsn)
    have hsq : ((M - 1) * Real.sqrt ((n : ℝ) / 16)) ^ 2 = (M - 1) ^ 2 * ((n : ℝ) / 16) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq, ← div_div, div_right_comm] at hcheb
    have hcheb2 : cherryVariance n / ((n : ℝ) / 16) / (M - 1) ^ 2 ≤ 2 / (M - 1) ^ 2 :=
      div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
    linarith
  -- Bound the middle sum `|uniformProb n (-M ≤ tOf c ≤ x) - ∫ (-M)..x, φ| < ε / 2`!
  have hmid_bound :
      |uniformProb n (fun c => -M ≤ tOf c ∧ tOf c ≤ x) -
        ∫ t in (-M)..x, gaussianPDFReal 0 1 t| < ε / 2 :=
    mid_sum_approx hε hδ hMx rfl hn100 hclt_n hstep_small hM_le_n8
  -- Combine `htail_bound`, `hcdf_M`, `hcdf_diff`, and `hmid_bound`.
  have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1) (-M) := cdf_nonneg (gaussianReal 0 1) (-M)
  have htail_nn : 0 ≤ uniformProb n (fun c => tOf c < -M) := uniformProb_nonneg n _
  have hre : uniformProb n (fun c => tOf c ≤ x) - cdf (gaussianReal 0 1) x =
      (uniformProb n (fun c => -M ≤ tOf c ∧ tOf c ≤ x) - ∫ t in (-M)..x, gaussianPDFReal 0 1 t) +
      uniformProb n (fun c => tOf c < -M) - cdf (gaussianReal 0 1) (-M) := by
    rw [hsplit_prob, ← hcdf_diff]; ring
  rw [hre]
  have htri :
      |(uniformProb n (fun c => -M ≤ tOf c ∧ tOf c ≤ x) -
          ∫ t in (-M)..x, gaussianPDFReal 0 1 t) +
        uniformProb n (fun c => tOf c < -M) - cdf (gaussianReal 0 1) (-M)| ≤
      |uniformProb n (fun c => -M ≤ tOf c ∧ tOf c ≤ x) -
        ∫ t in (-M)..x, gaussianPDFReal 0 1 t| +
      |uniformProb n (fun c => tOf c < -M)| + |cdf (gaussianReal 0 1) (-M)| := by
    linarith [abs_sub ((uniformProb n (fun c => -M ≤ tOf c ∧ tOf c ≤ x) -
        ∫ t in (-M)..x, gaussianPDFReal 0 1 t) + uniformProb n (fun c => tOf c < -M))
        (cdf (gaussianReal 0 1) (-M)),
      abs_add_le (uniformProb n (fun c => -M ≤ tOf c ∧ tOf c ≤ x) -
        ∫ t in (-M)..x, gaussianPDFReal 0 1 t) (uniformProb n (fun c => tOf c < -M))]
  rw [abs_of_nonneg htail_nn, abs_of_nonneg hcdf_nn] at htri
  linarith

end WantedExt.Biology.ComputationalBiology.CherryDistributionWanted

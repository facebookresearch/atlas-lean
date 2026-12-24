/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.UniversalTreeSet
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Logic.Equiv.Fintype
import MathlibExt.Combinatorics.Matching.GallaiLemma
import MathlibExt.Combinatorics.Order.Dilworth
import MathlibExt.Combinatorics.SimpleGraph.KneserLovasz
import MathlibExt.GraphTheory.GallaiEdmondsDeletion

/-! # The minimum number of trees displaying all splits

For `m = n / 2`, count *sides* of size `m`, not unordered splits. This treats even and odd
`n` together: the distinct middle sides displayed by one tree are pairwise disjoint. Conversely,
a chain cover indexed by these sides lets us combine the chains for disjoint sides in one tree.
For odd `n` we derive the required matching from Gallai's factor-criticality lemma.

## References

* [M. Hendriksen and N. Kapust, *On the Comparison of Incompatibility of Split Systems
  Across Different Numbers of Taxa* (Lemmas 3.1–3.3, Theorem 4.1)][hendriksen2021comparison].
-/

namespace WantedExt.Biology.UniversalTreeSetWanted

open Finset SimpleGraph
open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted
open MathlibExt.Combinatorics.Matching GallaiEdmonds
open MathlibExt.Combinatorics.Order.DilworthWanted

variable {n m : ℕ}

private theorem middle_adj (hm : 0 < m) {x y : KneserVertex n m}
    (h : Disjoint x.val y.val) : (kneserGraph n m).Adj x y := by
  refine ⟨h, ?_⟩
  rintro rfl
  obtain ⟨a, ha⟩ := card_pos.mp (hm.trans_eq x.property.symm)
  exact disjoint_left.mp h ha ha

-- Exchange a taxon outside the target for one in it. The complement of the enlarged
-- side is a common neighbor, so each exchange takes two steps.
private theorem middle_reachable (hm : 0 < m) (hn : n = 2 * m + 1)
    (x y : KneserVertex n m) : (kneserGraph n m).Reachable x y := by
  induction hk : (x.val \ y.val).card using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hxy : x = y
    · exact hxy ▸ Reachable.rfl
    obtain ⟨a, ha, ha'⟩ := not_subset.mp (show ¬x.val ⊆ y.val from
      fun h ↦ hxy (Subtype.ext (eq_of_subset_of_card_le h (by rw [x.prop, y.prop]))))
    obtain ⟨b, hb, hb'⟩ := not_subset.mp (show ¬y.val ⊆ x.val from
      fun h ↦ hxy (Subtype.ext (eq_of_subset_of_card_le h (by rw [x.prop, y.prop])).symm))
    let s := insert b x.val
    have hs : s.card = m + 1 := by simp [s, hb', x.prop]
    let w : KneserVertex n m := ⟨sᶜ, by rw [card_compl, Fintype.card_fin, hs]; omega⟩
    let z : KneserVertex n m := ⟨s.erase a, by
      rw [card_erase_of_mem (mem_insert_of_mem ha), hs, Nat.add_sub_cancel]⟩
    have hxw : (kneserGraph n m).Adj x w :=
      middle_adj hm (disjoint_compl_right_iff.mpr (subset_insert b x.val))
    have hwz : (kneserGraph n m).Adj w z :=
      middle_adj hm (disjoint_compl_left_iff.mpr (erase_subset a s))
    have hlt : z.val \ y.val ⊂ x.val \ y.val := by
      have hsub : z.val \ y.val ⊆ s \ y.val := sdiff_subset_sdiff (erase_subset _ _) Subset.rfl
      rw [show s = insert b x.val from rfl, insert_sdiff_of_mem _ hb] at hsub
      exact (ssubset_iff_of_subset hsub).mpr ⟨a, mem_sdiff.mpr ⟨ha, ha'⟩,
        fun h ↦ notMem_erase _ _ (mem_sdiff.mp h).1⟩
    exact hxw.reachable.trans (hwz.reachable.trans (ih _ ((card_lt_card hlt).trans_eq hk) z rfl))

-- Relabelling the taxa carries a maximum matching missing x to one missing y.
-- By the deletion criterion, no single deletion lowers the matching number.
private theorem matchingNum_delete_middle {M : (kneserGraph n m).Subgraph}
    (hM : IsMaximumMatching _ M) {x : KneserVertex n m} (hx : x ∉ M.verts)
    (y : KneserVertex n m) :
    matchingNum ((kneserGraph n m).induce {y}ᶜ) = matchingNum (kneserGraph n m) := by
  let G := kneserGraph n m
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq x.val y.val (x.prop.trans y.prop.symm)
  let f (v : KneserVertex n m) : KneserVertex n m :=
    ⟨v.val.map σ.toEmbedding, (card_map _).trans v.prop⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (map_inj.mp (congrArg Subtype.val h))
  let e : G →g G := {
    toFun := f
    map_rel' := fun h ↦ ⟨(disjoint_map σ.toEmbedding).mpr h.1, hf.ne h.2⟩ }
  have he : Function.Injective e := hf
  refine (matchingNum_delete_set G {y}).2.2.mpr ⟨M.map e, ⟨hM.1.map e he, ?_⟩, ?_⟩
  · intro N hN
    rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective he)]
    exact hM.le_ncard hN
  · apply Set.disjoint_singleton_right.mpr
    rintro ⟨v, hv, hvy⟩
    have hex : e x = y := Subtype.ext hσ
    exact hx (he (hvy.trans hex.symm) ▸ hv)

private theorem middle_matching (hm : 0 < m) (hn : n = 2 * m ∨ n = 2 * m + 1) :
    ∃ M : (kneserGraph n m).Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ 1 := by
  rcases hn with hn | hn
  · -- For even n the graph itself pairs each side with its complement.
    refine ⟨⊤, ?_, by simp⟩
    intro x _
    have hc : x.valᶜ.card = m := by rw [card_compl, Fintype.card_fin, x.prop]; omega
    refine ⟨⟨x.valᶜ, hc⟩, Subgraph.top_adj.mpr (middle_adj hm disjoint_compl_right), ?_⟩
    intro y hy
    have hd := (Subgraph.top_adj.mp hy).1
    exact Subtype.ext (eq_of_subset_of_card_le (le_compl_iff_disjoint_left.mpr hd)
      (hc.trans y.prop.symm).le)
  obtain ⟨M, hM⟩ := exists_maximum_matching (kneserGraph n m)
  refine ⟨M, hM.1, ?_⟩
  rcases (M.vertsᶜ).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  have hc : (kneserGraph n m).Connected :=
    { preconnected := middle_reachable hm hn, nonempty := ⟨x⟩ }
  obtain ⟨-, hodd, hnum⟩ := factorCritical_of_matchingNum_delete_eq _ hc
    (matchingNum_delete_middle hM hx)
  have hsize := matching_exposed_add _ hM.1
  rw [hM.ncard_eq_matchingNum, hnum] at hsize
  obtain ⟨k, hk⟩ := hodd
  omega

-- A minimum chain cover has at most as many members as there are middle sides.
-- Assigning each middle side a containing chain therefore indexes the whole cover.
private theorem middle_chains (hm : n / 2 = m) :
    ∃ C : KneserVertex n m → Finset (Finset (Fin n)),
      (∀ x, IsChain (· ⊆ ·) (C x : Set (Finset (Fin n)))) ∧
      ∀ A : Finset (Fin n), A.card ≤ m → ∃ x, A ∈ C x ∧ A ⊆ x.val := by
  obtain ⟨D, ⟨hd, hcover⟩, hsize⟩ :=
    exists_isChainCoverFin_card_eq_minChainCoverSize (α := Finset (Fin n))
  obtain ⟨B, hb, hbsize⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := Finset (Fin n))
  have hle : Fintype.card D ≤ Fintype.card (KneserVertex n m) := by
    rw [Fintype.card_coe, hsize, ← dilworth_decomposition, ← hbsize, Fintype.card_finset_len,
      Fintype.card_fin, ← hm]
    simpa only [Fintype.card_fin] using IsAntichain.sperner (𝒜 := B) hb
  have pick (x : KneserVertex n m) : ∃ d : D, x.val ∈ d.val := by
    obtain ⟨d, h, hx⟩ := hcover x.val
    exact ⟨⟨d, h⟩, hx⟩
  choose f hf using pick
  have hinj : Function.Injective f := by
    intro x y h
    have hx : x.val ∈ (f y).val := h ▸ hf x
    rcases (hd _ (f y).prop).total hx (hf y) with hxy | hyx
    · exact Subtype.ext (eq_of_subset_of_card_le hxy (by rw [x.prop, y.prop]))
    · exact Subtype.ext (eq_of_subset_of_card_le hyx (by rw [x.prop, y.prop])).symm
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hle⟩).2
  refine ⟨fun x ↦ (f x).val, fun x ↦ hd _ (f x).prop, ?_⟩
  intro A hA
  obtain ⟨d, hdD, had⟩ := hcover A
  obtain ⟨x, hx⟩ := hsur ⟨d, hdD⟩
  have ha : A ∈ (f x).val := by rw [hx]; exact had
  refine ⟨x, ha, ?_⟩
  rcases (hd _ (f x).prop).total ha (hf x) with h | h
  · exact h
  · exact (eq_of_subset_of_card_le h (hA.trans_eq x.prop.symm)).symm.subset

-- A group can contain any number of pairwise disjoint middle sides. In particular,
-- all three singleton sides can go in the same group when n = 3.
private theorem trees_of_groups (hn : 2 ≤ n) (hm : n / 2 = m) {ι : Type} [inst : Fintype ι]
    (g : KneserVertex n m → ι)
    (hg : ∀ x y, g x = g y → x ≠ y → Disjoint x.val y.val) :
    ∃ T, IsUniversalTreeSet n (Fintype.card ι) T := by
  classical
  obtain ⟨C, hC, hcover⟩ := middle_chains hm
  let F (i : ι) := univ.filter fun A : Finset (Fin n) ↦
    A.Nonempty ∧ Aᶜ.Nonempty ∧ ∃ x, g x = i ∧ A ∈ C x ∧ A ⊆ x.val
  have display (i : ι) : ∃ t : UnrootedBinaryTree (Fin n), F i ⊆ edgeSplits t := by
    apply (splits_equivalence (by rw [Fintype.card_fin]; omega) (F i) (fun _ h ↦
      ⟨(mem_filter.mp h).2.1, (mem_filter.mp h).2.2.1⟩)).mpr
    intro A hA B hB
    obtain ⟨x, hx, hax, hsub⟩ := (mem_filter.mp hA).2.2.2
    obtain ⟨y, hy, hby, hsub'⟩ := (mem_filter.mp hB).2.2.2
    by_cases he : x = y
    · subst y
      rcases (hC x).total hax hby with h | h
      · exact Or.inr (Or.inl (disjoint_compl_right_iff.mpr h))
      · exact Or.inr (Or.inr (Or.inl (disjoint_compl_left_iff.mpr h)))
    · exact Or.inl ((hg x y (hx.trans hy.symm) he).mono hsub hsub')
  choose t ht using display
  let e := Fintype.equivFin ι
  have small (A : Finset (Fin n)) (ha : A.Nonempty) (hc : Aᶜ.Nonempty) (hle : A.card ≤ m) :
      ∃ i, A ∈ edgeSplits (t (e.symm i)) := by
    obtain ⟨x, hx, hsub⟩ := hcover A hle
    refine ⟨e (g x), ?_⟩
    rw [e.symm_apply_apply]
    exact ht _ (mem_filter.mpr ⟨mem_univ _, ha, hc, x, rfl, hx, hsub⟩)
  refine ⟨fun i ↦ t (e.symm i), fun A ha hc ↦ ?_⟩
  by_cases h : A.card ≤ m
  · exact (small A ha hc h).imp fun _ hi ↦ Or.inl hi
  · have hle : Aᶜ.card ≤ m := by rw [card_compl, Fintype.card_fin]; omega
    exact (small _ hc (by rwa [compl_compl]) hle).imp fun _ hi ↦ Or.inr hi

-- Give each matching edge one group and each uncovered side its own group.
private theorem small_universal (hn : 2 ≤ n) (h : n = 2 * m ∨ n = 2 * m + 1) :
    ∃ k, 2 * k ≤ n.choose m + 1 ∧ ∃ T, IsUniversalTreeSet n k T := by
  classical
  obtain ⟨M, hM, hd⟩ := middle_matching (by omega : 0 < m) h
  let I := ↥M.edgeSet ⊕ ↥(M.vertsᶜ)
  let g (x : KneserVertex n m) : I :=
    if hx : x ∈ M.verts then .inl (hM.toEdge ⟨x, hx⟩) else .inr ⟨x, hx⟩
  refine ⟨Fintype.card I, ?_, trees_of_groups hn (by omega) g ?_⟩
  · have hs := matching_exposed_add _ hM
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin] at hs
    rw [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    omega
  intro x y he hne
  unfold g at he
  split at he <;> split at he
  · rename_i hx hy
    have he' := Sum.inl.inj he
    have hx' := hM.mem_coe_toEdge hx
    rw [he'] at hx'
    have hmem := (hM.toEdge ⟨y, hy⟩).prop
    rw [(Sym2.mem_and_mem_iff hne).mp ⟨hx', hM.mem_coe_toEdge hy⟩] at hmem
    exact (M.adj_sub (Subgraph.mem_edgeSet.mp hmem)).1
  · contradiction
  · contradiction
  · exact (hne (congrArg Subtype.val (Sum.inr.inj he))).elim

-- Two distinct compatible middle sides cannot be nested. If their complements
-- are disjoint, the sides themselves must be complementary (the even case).
private theorem middle_disjoint (hn : 2 * m ≤ n) {x y : KneserVertex n m}
    (hne : x ≠ y) (hc : Compatible x.val y.val) : Disjoint x.val y.val := by
  rcases hc with h | h | h | h
  · exact h
  · exact (hne (Subtype.ext (eq_of_subset_of_card_le (disjoint_compl_right_iff.mp h)
      (by rw [x.prop, y.prop])))).elim
  · exact (hne (Subtype.ext (eq_of_subset_of_card_le (disjoint_compl_left_iff.mp h)
      (by rw [x.prop, y.prop])).symm)).elim
  · have he : x.valᶜ = y.val := eq_of_subset_of_card_le (disjoint_compl_right_iff.mp h)
      (by rw [card_compl, Fintype.card_fin, x.prop, y.prop]; omega)
    rw [← he]
    exact disjoint_compl_right

private theorem middle_count {k : ℕ} {T : Fin k → UnrootedBinaryTree (Fin n)}
    (hT : IsUniversalTreeSet n k T) (hn : 2 * m ≤ n) (hlt : n < 3 * m) :
    n.choose m ≤ 2 * k := by
  have display (x : KneserVertex n m) :
      ∃ i, x.val ∈ edgeSplits (T i) ∨ x.valᶜ ∈ edgeSplits (T i) :=
    hT _ (card_pos.mp (by rw [x.prop]; omega))
      (card_pos.mp (by rw [card_compl, Fintype.card_fin, x.prop]; omega))
  choose f hf using display
  have bound (i : Fin k) : #{x | f x = i} ≤ 2 := by
    let S := univ.filter fun x ↦ f x = i
    have hd : (S : Set (KneserVertex n m)).PairwiseDisjoint Subtype.val := by
      intro x hx y hy hne
      apply middle_disjoint hn hne
      have hx' := hf x
      have hy' := hf y
      rw [(mem_filter.mp hx).2] at hx'
      rw [(mem_filter.mp hy).2] at hy'
      rcases hx' with ha | ha <;> rcases hy' with hb | hb
      · exact compatible_of_mem_edgeSplits ha hb
      · exact compatible_compl_right.mp (compatible_of_mem_edgeSplits ha hb)
      · exact compatible_compl_left.mp (compatible_of_mem_edgeSplits ha hb)
      · exact compatible_compl_left.mp (compatible_compl_right.mp
          (compatible_of_mem_edgeSplits ha hb))
    have hsum := card_le_univ (S.biUnion Subtype.val)
    rw [card_biUnion hd, sum_const_nat (fun x _ ↦ x.prop), Fintype.card_fin] at hsum
    change S.card ≤ 2
    by_contra! h
    exact hlt.not_ge ((Nat.mul_le_mul_right m h).trans hsum)
  have h := card_le_mul_card_image_of_maps_to (s := univ) (f := f)
    (fun _ _ ↦ mem_univ _) 2 (fun i _ ↦ bound i)
  simpa only [card_univ, Fintype.card_finset_len, Fintype.card_fin] using h

private theorem minimum_attained {k : ℕ} {T : Fin k → UnrootedBinaryTree (Fin n)}
    (hT : IsUniversalTreeSet n k T) : universalIncompatibility n ≤ k ∧
      ∃ U, IsUniversalTreeSet n (universalIncompatibility n) U := by
  have hk : k ∈ {j | ∃ U, IsUniversalTreeSet n j U} := ⟨T, hT⟩
  exact ⟨Nat.sInf_le hk, Nat.sInf_mem ⟨k, hk⟩⟩

/-- **Minimal size of a universal tree set** (Hendriksen and Kapust 2020, Theorem 4.1):
for `n = 2` or `n ≥ 4`, writing `n = 2 * m` or `n = 2 * m + 1`, the universal
incompatibility is `U(n) = ⌈(1 / 2) * C(n, m)⌉`. For `n = 3` every split is trivial and
the star tree displays all of them, so `U(3) = 1` (the formula would give `2`); this
corrects the printed Theorem 4.1, which states the formula for every `n ≥ 2`, by the
source's own remark after Lemma 3.2.

Source: Hendriksen and Kapust, Bulletin of Mathematical Biology 83 (2021), 78, Theorem 4.1
and the remark after Lemma 3.2. -/
public theorem universalIncompatibility_eq :
    (∀ n m : ℕ, (n = 2 ∨ 4 ≤ n) → (n = 2 * m ∨ n = 2 * m + 1) →
      universalIncompatibility n = ⌈(n.choose m : ℝ) / 2⌉₊)
      ∧ universalIncompatibility 3 = 1 := by
  constructor
  · intro n m hn h
    obtain ⟨k, hk, T, hT⟩ := small_universal (by omega) h
    obtain ⟨hle, U, hU⟩ := minimum_attained hT
    have hlow := middle_count (m := m) hU (by omega) (by omega)
    have ceil (a : ℕ) : ⌈(n.choose m : ℝ) / 2⌉₊ ≤ a ↔ n.choose m ≤ a * 2 := by
      rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      norm_cast
    have hup := (ceil _).mp le_rfl
    exact le_antisymm (by omega) ((ceil _).mpr (by omega))
  · have singletons (x y : KneserVertex 3 1) (hne : x ≠ y) : Disjoint x.val y.val := by
      obtain ⟨a, ha⟩ := card_eq_one.mp x.prop
      obtain ⟨b, hb⟩ := card_eq_one.mp y.prop
      have hab : a ≠ b := fun h ↦ hne (Subtype.ext (by rw [ha, hb, h]))
      simp [ha, hb, hab]
    obtain ⟨T, hT⟩ := trees_of_groups (n := 3) (m := 1) (by decide) rfl (fun _ ↦ ())
      (fun x y _ ↦ singletons x y)
    obtain ⟨hle, U, hU⟩ := minimum_attained hT
    obtain ⟨i, -⟩ := hU {0} (singleton_nonempty _) ⟨1, by simp⟩
    rw [Fintype.card_unit] at hle
    exact le_antisymm hle (Nat.succ_le_of_lt (Fin.pos i))

end WantedExt.Biology.UniversalTreeSetWanted

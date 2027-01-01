/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section

section
namespace MathlibExt.Combinatorics.Matroid.RadoWanted

/-! # Rado's matroidal marriage theorem

Finite Rado matroidal marriage iff Hall-Rado rank condition.
R. Rado, Quarterly J. Math. os-13 (1942), DOI 10.1093/qmath/os-13.1.83.
-/

open Set in
private theorem rado_aux
    {E : Type*} [Finite E] (n : ℕ)
    {I' : Type*} [Fintype I'] (M' : Matroid E) (A' : I' → Set E)
    (hcard : Fintype.card I' ≤ n)
    (hcond : ∀ J : Finset I', (J.card : ℕ∞) ≤ M'.eRk (⋃ i ∈ J, A' i)) :
    ∃ f : I' → E, Function.Injective f ∧ (∀ i, f i ∈ A' i) ∧ M'.Indep (Set.range f) := by
  classical
  -- Shrink the family pointwise while preserving all the rank bounds.
  let P (B : I' → Set E) := ∀ J : Finset I', (J.card : ℕ∞) ≤ M'.eRk (⋃ j ∈ J, B j)
  obtain ⟨B, hBA, hmin⟩ := exists_minimal_le_of_wellFoundedLT P A' hcond
  have hsingle (i : I') : ∃ x, B i = {x} := by
    have hpos : 1 ≤ M'.eRk (B i) := by simpa using hmin.prop {i}
    obtain ⟨x, hx⟩ := encard_pos.mp (zero_lt_one.trans_le (hpos.trans (M'.eRk_le_encard _)))
    refine ⟨x, ?_⟩
    by_contra hne
    -- Replacing B i by any proper subset S must violate a bound on some insert i J.
    have witness (S : Set E) (hS : S ⊂ B i) : ∃ J : Finset I', i ∉ J ∧
        M'.eRk (S ∪ ⋃ j ∈ J, B j) ≤ J.card := by
      by_contra! h
      refine hmin.not_lt (y := Function.update B i S) ?_ (update_lt_self_iff.mpr hS)
      have heq (J : Finset I') (hi : i ∉ J) :
          (⋃ j ∈ J, Function.update B i S j) = ⋃ j ∈ J, B j :=
        iUnion₂_congr fun j hj ↦ Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
      intro J
      by_cases hi : i ∈ J
      · rw [← Finset.insert_erase hi, Finset.set_biUnion_insert, Function.update_self,
          heq _ (Finset.notMem_erase _ _), Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
          Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt (h _ (Finset.notMem_erase _ _))
      · rw [heq J hi]
        exact hmin.prop J
    -- Split B i into {x} and the remaining points. The two witness sets have rank sum
    -- at most |J| + |K|, but their intersection covers J ∩ K and their union covers
    -- insert i (J ∪ K), giving a lower bound of |J| + |K| + 1 by submodularity.
    have hxB := singleton_subset_iff.mpr hx
    obtain ⟨J, hiJ, hJ⟩ := witness {x} (ssubset_iff_subset_ne.mpr ⟨hxB, Ne.symm hne⟩)
    obtain ⟨K, hiK, hK⟩ := witness _ (sdiff_singleton_ssubset.mpr hx)
    have hsum := (M'.eRk_inter_add_eRk_union_le _ _).trans (add_le_add hJ hK)
    rw [union_union_union_comm {x} _ (B i \ {x}) _, union_sdiff_cancel hxB] at hsum
    have hU := hmin.prop (insert i (J ∪ K))
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_union,
      Finset.card_insert_of_notMem (Finset.notMem_union.mpr ⟨hiJ, hiK⟩)] at hU
    have hle : ((J ∩ K).card : ℕ∞) + ↑((J ∪ K).card + 1) ≤ (J.card : ℕ∞) + K.card := by
      refine (add_le_add ((hmin.prop (J ∩ K)).trans (M'.eRk_mono ?_)) hU).trans hsum
      refine iUnion₂_subset fun j hj z hz ↦ ?_
      obtain ⟨hjJ, hjK⟩ := Finset.mem_inter.mp hj
      exact ⟨Or.inr (mem_biUnion hjJ hz), Or.inr (mem_biUnion hjK hz)⟩
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.add_assoc, Finset.card_inter_add_card_union,
      ENat.natCast_le_natCast] at hle
    exact Nat.not_succ_le_self _ hle
  -- The full rank bound forces the chosen image to have full size and to be independent.
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hsingle
  have hrank : (univ : Set I').encard ≤ M'.eRk (f '' univ) := by
    simpa [hf, iUnion_singleton_eq_range, ENat.card_eq_coe_fintype_card] using hmin.prop Finset.univ
  have hfin : (univ : Set I').Finite := by
    apply finite_of_encard_le_coe (k := n)
    simpa [ENat.card_eq_coe_fintype_card] using hcard
  have himage := encard_image_le f univ
  have heq := himage.antisymm (hrank.trans (M'.eRk_le_encard _))
  refine ⟨f, injOn_univ.mp (hfin.injOn_of_encard_image_eq heq), ?_, ?_⟩
  · intro i
    exact hBA i (by simp [hf])
  · rw [← image_univ]
    exact (M'.isRkFinite_of_finite (hfin.image f)).indep_of_encard_le_eRk (himage.trans hrank)

/--
**Rado's theorem on independent transversals, arbitrary ground set.** Let $I$ and $E$ be finite
sets, let $M$ be a matroid with ground set $E(M) \subseteq E$, and let $(A_i)_{i \in I}$ be a
family of subsets of $E$. Then there is an injective map $f : I \to E$ such that $f(i) \in A_i$
for every $i \in I$ and the image $f(I)$ is independent in $M$, if and only if
$|J| \le r_M\bigl(\bigcup_{i \in J} A_i\bigr)$ for every $J \subseteq I$, where $r_M(X)$ denotes
the rank in $M$ of $X \cap E(M)$.
-/
theorem rado_matroidal_marriage' {I E : Type*} [Finite I] [Finite E] {M : Matroid E}
    (A : I → Set E) :
    (∃ f : I → E, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧
      M.Indep (Set.range f)) ↔
    ∀ J : Finset I, (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, A i) := by
  classical
  have := Fintype.ofFinite I
  constructor
  · rintro ⟨f, hf_inj, hf_mem, hf_indep⟩ J
    have h_img_sub : (f '' (↑J : Set I)) ⊆ (⋃ i ∈ (↑J : Set I), A i) := by
      rintro y ⟨j, hj, rfl⟩
      exact Set.mem_biUnion hj (hf_mem j)
    have h_indep_img : M.Indep (f '' (↑J : Set I)) :=
      hf_indep.subset (Set.image_subset_range f _)
    calc (J.card : ℕ∞) = (f '' (↑J : Set I)).encard := by
          rw [hf_inj.encard_image, Set.encard_coe_eq_coe_finsetCard]
      _ = M.eRk (f '' (↑J : Set I)) := by rw [h_indep_img.eRk_eq_encard]
      _ ≤ M.eRk (⋃ i ∈ (↑J : Set I), A i) := (Matroid.eRk_mono M) h_img_sub
  · intro hHall
    exact rado_aux (Fintype.card I) M A le_rfl hHall

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
set_option linter.unusedVariables false in
/--
**Rado's theorem on independent transversals.** Let $I$ and $E$ be finite sets, let $M$ be a
matroid whose ground set is all of $E$, and let $(A_i)_{i \in I}$ be a family of subsets of $E$.
Then there is an injective map $f : I \to E$ such that $f(i) \in A_i$ for every $i \in I$ and
the image $f(I)$ is independent in $M$, if and only if
$|J| \le r_M\bigl(\bigcup_{i \in J} A_i\bigr)$ for every $J \subseteq I$, where $r_M$ is the rank
function of $M$.

The hypothesis that the ground set of $M$ is all of $E$ is not needed.

Proves `Wanted` entry `rado_matroidal_marriage`.

Source: R. Rado, Quart. J. Math. os-13 (1942), DOI 10.1093/qmath/os-13.1.83.
-/
theorem rado_matroidal_marriage
    {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {M : Matroid E} (hM : M.E = Set.univ) (A : I → Set E) :
    (∃ f : I → E, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧
      M.Indep (Set.range f)) ↔
    ∀ J : Finset I, (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, A i) :=
  rado_matroidal_marriage' A

end MathlibExt.Combinatorics.Matroid.RadoWanted

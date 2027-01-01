/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Intersecting families with full covering number (Erdős Problem 21)

Erdős Problem 21 (Erdős and Lovász): let `f(n)` be the least size of an intersecting family `𝓕` of
`n`-element sets such that every set of at most `n - 1` elements is disjoint from some member of
`𝓕`. Is `f(n) ≪ n`?
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Nat.Pairing
import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Base
import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Incidence
import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Lift
import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.PrimeSizes
import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Sampling
import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Weights

namespace MathlibExt.Combinatorics.ErdosLovaszCoverFamilyErdosProblem21Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #21, https://www.erdosproblems.com/21 (status PROVED
(LEAN)). UnsolvedMath record UM-30006683 (`EP-21`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Sets are finite subsets of `ℕ` (the ground set is immaterial). `f(n) ≪ n` is stated without `f`: for
some `C` and every `n ≥ 1` such a family of size at most `C n` exists. Compared with the
formal-conjectures statement `ErdosProblems/21.lean` (`f` as an infimum with `f n ≤ C n` eventually,
equivalent; no code imported).
-/

/-- **Erdős–Lovász family.** For a natural number $n$, a finite family $\mathcal{F}$ of finite
sets of natural numbers is an Erdős–Lovász family of order $n$ when every member of
$\mathcal{F}$ has exactly $n$ elements, any two members of $\mathcal{F}$ (not necessarily
distinct) have a common element, and every set of at most $n - 1$ natural numbers is disjoint
from some member of $\mathcal{F}$, where $n - 1$ is read as $0$ when $n = 0$. -/
@[expose] public def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- **Erdős Problem 21 (Erdős–Lovász).** The statement that there is a natural number $C$ such
that for every $n \ge 1$ there is a finite family $\mathcal{F}$ of finite sets of natural numbers
in which every member has exactly $n$ elements, any two members have a common element, every
set of at most $n - 1$ natural numbers is disjoint from some member, and
$|\mathcal{F}| \le C n$. This expresses $f(n) \ll n$, where $f(n)$ is the least size of such a
family. -/
@[expose] public def intersectingFamilyFullCoverLinearSize : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card ≤ C * n

/-!
For large orders, use the weighted plane of order eleven. Replace each point by a
separate ground set, tagging the elements by their point. On each marked line a
tuple of labels selects one block per point. Any two such edges meet, even before
sampling. A putative small cover leaves a box of disjoint choices to which one of
the two guarantees of `sample_boxes` applies.
-/

open MathlibExt.Combinatorics.ErdosLovaszCoverFamily
open Finset

private abbrev Tuple (P Q : ℕ) (k : Mark) :=
  ∀ v : ↥(line k.1), Fin (labels P Q k v)

private noncomputable def tag (v : Point) : ℕ ↪ ℕ where
  toFun := Nat.pair (Fintype.equivFin Point v).val
  inj' _ _ h := (Nat.pair_eq_pair.mp h).2

private theorem different_tags {v w : Point} (h : v ≠ w) (s t : Finset ℕ) :
    Disjoint (s.map (tag v)) (t.map (tag w)) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a, _, rfl⟩ := mem_map.mp hz
  obtain ⟨b, _, hab⟩ := mem_map.mp hz'
  exact h ((Fintype.equivFin Point).injective (Fin.ext (Nat.pair_eq_pair.mp hab).1.symm))

private noncomputable def localSet (S : Finset ℕ) (v : Point) : Finset ℕ :=
  S.preimage (tag v) (tag v).injective.injOn

private theorem sum_localSet (S : Finset ℕ) : ∑ v, (localSet S v).card ≤ S.card := by
  let f := fun v ↦ (localSet S v).map (tag v)
  have h : univ.biUnion f ⊆ S := by
    intro z hz
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    exact mem_preimage.mp hx
  have hd : (↑(univ : Finset Point) : Set Point).PairwiseDisjoint f :=
    fun _ _ _ _ h ↦ different_tags h _ _
  have hc := card_le_card h
  rw [card_biUnion hd] at hc
  simpa only [f, card_map] using hc

variable {P Q : ℕ} (B : Blocks P Q)

private noncomputable def edge (k : Mark) (t : Tuple P Q k) : Finset ℕ :=
  univ.biUnion fun v : ↥(line k.1) ↦ (B.block k v (t v)).map (tag v)

private theorem edge_card (k : Mark) (t : Tuple P Q k) : (edge B k t).card = 11 * P + Q := by
  unfold edge
  rw [card_biUnion]
  · simp only [card_map, B.size]
    rw [← sum_weight_line P Q k.1, sum_subtype (line k.1) (p := fun v ↦ v ∈ line k.1)
      (fun _ ↦ Iff.rfl)]
  · intro i _ j _ hij
    exact different_tags (fun h ↦ hij (Subtype.ext h)) _ _

private theorem edge_meet {k l : Mark} (hk : Sum.inl k.2 ∈ line k.1)
    (hl : Sum.inl l.2 ∈ line l.1) (t : Tuple P Q k) (u : Tuple P Q l) :
    (edge B k t ∩ edge B l u).Nonempty := by
  obtain ⟨v, hv, hw, h⟩ := common_crossing k l hk hl
  obtain ⟨x, hx⟩ := B.meet k l v h (t ⟨v, hv⟩) (u ⟨v, hw⟩)
  refine ⟨tag v x, mem_inter.mpr ⟨?_, ?_⟩⟩
  · exact mem_biUnion.mpr ⟨⟨v, hv⟩, mem_univ _, mem_map.mpr ⟨x, (mem_inter.mp hx).1, rfl⟩⟩
  · exact mem_biUnion.mpr ⟨⟨v, hw⟩, mem_univ _, mem_map.mpr ⟨x, (mem_inter.mp hx).2, rfl⟩⟩

private theorem boxes_for_mark (hP : 10000 ≤ P) (hlo : 9 * P ≤ 4 * Q)
    (hhi : 4 * Q < 11 * P) (S : Finset ℕ) (hs : S.card < 11 * P + Q) :
    ∃ k : Mark, Sum.inl k.2 ∈ line k.1 ∧ ∃ G : ∀ v : ↥(line k.1), Finset (Fin (labels P Q k v)),
      ((∀ v, P ≤ 10000 * (G v).card) ∨
        ∃ j d, 1 ≤ d ∧ 10000 * d ≤ P ∧ d ≤ (G j).card ∧
          (∑ i ∈ univ.erase j, (labels P Q k i - (G i).card)) ≤ 24 * d) ∧
      ∀ t : Tuple P Q k, (∀ v, t v ∈ G v) → Disjoint S (edge B k t) := by
  let s := fun v ↦ (localSet S v).card
  obtain ⟨k, hk, hb⟩ := budget_escape hP hlo hhi s ((sum_localSet S).trans_lt hs)
  let G := fun v : ↥(line k.1) ↦ univ.filter fun a ↦ Disjoint (localSet S v) (B.block k v a)
  have hcost (v : ↥(line k.1)) : labels P Q k v - (G v).card ≤
      if v.val = Sum.inl k.2 then 2 * s v else s v := by
    have he := card_filter_add_card_filter_not (s := univ)
      (fun a ↦ Disjoint (localSet S v) (B.block k v a))
    rw [card_univ, Fintype.card_fin] at he
    conv_lhs => lhs; rw [← he]
    rw [Nat.add_sub_cancel_left]
    exact B.cost k v (localSet S v)
  refine ⟨k, hk, G, ?_, ?_⟩
  · rcases hb with h | ⟨j, hj, hj', d, hd, hsmall, hmiss, hrest⟩
    · left
      intro v
      have := h v v.property
      have := hcost v
      omega
    · let w : ↥(line k.1) := ⟨j, hj⟩
      refine Or.inr ⟨w, d, hd, hsmall, ?_, ?_⟩
      · have hc := hcost w
        have hw : labels P Q k w = weight P Q j := ite_eq_right hj'
        have hc' : labels P Q k w - (G w).card ≤ s j := hc.trans_eq (ite_eq_right hj')
        omega
      · have hsum : ∑ i ∈ univ.erase w, s i.val = ∑ v ∈ (line k.1).erase j, s v := by
          apply Nat.add_right_cancel (m := s j)
          rw [sum_erase_add _ _ hj]
          change (∑ i ∈ univ.erase w, s i.val) + s w.val = _
          rw [sum_erase_add _ (fun v : ↥(line k.1) ↦ s v.val) (mem_univ w)]
          exact (sum_subtype (line k.1) (fun _ ↦ Iff.rfl) s).symm
        refine (sum_le_sum (g := fun i ↦ 2 * s i.val) ?_).trans ?_
        · intro i _
          exact (hcost i).trans (by split <;> omega)
        · rw [← mul_sum, hsum]
          omega
  · intro t ht
    apply (disjoint_biUnion_right _ _ _).mpr
    intro v _
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz'
    exact disjoint_left.mp (mem_filter.mp (ht v)).2 (mem_preimage.mpr hz) hx

private theorem large_family :
    ∃ C : ℕ, ∀ P Q : ℕ, 10000 ≤ P → 9 * P ≤ 4 * Q → 4 * Q < 11 * P → Blocks P Q →
      ∃ F, IsErdosLovaszFamily (11 * P + Q) F ∧ F.card ≤ C * (11 * P + Q) := by
  obtain ⟨C, sample⟩ := sample_boxes
  refine ⟨Fintype.card Mark * C, ?_⟩
  intro P Q hP hlo hhi B
  have hsize (k : Mark) (v : ↥(line k.1)) :
      P ≤ 2 * labels P Q k v ∧ labels P Q k v ≤ 3 * P := by
    rcases v with ⟨v, _⟩
    cases v <;> simp only [labels, weight, Sum.elim_inl, Sum.elim_inr] <;> split <;> omega
  have samples (k : Mark) := sample (P := P) (ι := ↥(line k.1)) (fun v ↦ Fin (labels P Q k v))
    (by rw [Fintype.card_coe, card_line]) (by omega)
    (fun v ↦ by rw [Fintype.card_fin]; exact (hsize k v).1)
    (fun v ↦ by rw [Fintype.card_fin]; exact (hsize k v).2)
  choose F hF hit using samples
  let marks := univ.filter fun k : Mark ↦ Sum.inl k.2 ∈ line k.1
  have hmarks (k) : k ∈ marks ↔ Sum.inl k.2 ∈ line k.1 := by simp [marks]
  clear_value marks
  let E := fun k ↦ (F k).image (edge B k)
  refine ⟨marks.biUnion E, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A hA
    obtain ⟨k, _, ht⟩ := mem_biUnion.mp hA
    obtain ⟨t, _, rfl⟩ := mem_image.mp ht
    exact edge_card B k t
  · intro A hA D hD
    obtain ⟨k, hk, ht⟩ := mem_biUnion.mp hA
    obtain ⟨l, hl, hu⟩ := mem_biUnion.mp hD
    obtain ⟨t, _, rfl⟩ := mem_image.mp ht
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    exact edge_meet B ((hmarks k).mp hk) ((hmarks l).mp hl) t u
  · intro S hs
    obtain ⟨k, hk, G, hG, avoid⟩ := boxes_for_mark B hP hlo hhi S (by omega)
    obtain ⟨t, ht, htG⟩ := hit k G (by simpa only [Fintype.card_fin] using hG)
    exact ⟨edge B k t, mem_biUnion.mpr ⟨k, (hmarks k).mpr hk,
      mem_image_of_mem _ ht⟩, avoid t htG⟩
  · refine (card_biUnion_le_card_mul marks E (C * P) fun k _ ↦
      card_image_le.trans (hF k)).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul marks.card_le_univ (Nat.mul_le_mul_left _ (by omega))

private theorem finite_case (N n : ℕ) (hn : 1 ≤ n) (hlt : n < N) :
    ∃ F, IsErdosLovaszFamily n F ∧ F.card ≤ 2 ^ (2 * N) * n := by
  let U := range (2 * n - 1)
  have hU : U.card = 2 * n - 1 := card_range _
  refine ⟨U.powersetCard n, ⟨fun A hA ↦ (mem_powersetCard.mp hA).2, ?_, ?_⟩, ?_⟩
  · intro A hA D hD
    obtain ⟨ha, ha'⟩ := mem_powersetCard.mp hA
    obtain ⟨hd, hd'⟩ := mem_powersetCard.mp hD
    have := card_le_card (union_subset ha hd)
    have := card_union_add_card_inter A D
    exact card_pos.mp (by omega)
  · intro S hs
    obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (show n ≤ (U \ S).card from
      le_trans (by omega) (le_card_sdiff S U))
    exact ⟨A, mem_powersetCard.mpr ⟨hA.trans sdiff_subset, hcard⟩,
      disjoint_of_subset_right hA disjoint_sdiff⟩
  · have hsub : U.powersetCard n ⊆ U.powerset :=
      fun _ h ↦ mem_powerset.mpr (mem_powersetCard.mp h).1
    refine (card_le_card hsub).trans ?_
    rw [card_powerset, hU]
    exact (Nat.pow_le_pow_right (by decide) (show 2 * n - 1 ≤ 2 * N by omega)).trans
      (Nat.le_mul_of_pos_right _ hn)

/--
**Kahn's theorem on the Erdős–Lovász problem.** There is a natural number $C$ such that for
every $n \ge 1$ there is a finite family $\mathcal{F}$ of finite sets of natural numbers with
the following properties: every member of $\mathcal{F}$ has exactly $n$ elements, any two
members of $\mathcal{F}$ have a common element, every set of at most $n - 1$ natural numbers is
disjoint from some member of $\mathcal{F}$, and $|\mathcal{F}| \le C n$.

Kahn proved this, improving his earlier bound $O(n \log n)$ obtained from random lines in
projective planes; it answers Erdős Problem 21 in the affirmative.

Source: T. F. Bloom, Erdős
Problems, Problem #21, https://www.erdosproblems.com/21 (status PROVED (LEAN)); resolution: J. Kahn,
On a problem of Erdős and Lovász. II. n(r) = O(r), J. Amer. Math. Soc. 7 (1994), 125-143, main
theorem n(r) = O(r); erdosproblems.com/21: solved by Kahn [Ka94], https://doi.org/10.2307/2152722.
-/
public theorem intersectingFamilyFullCoverLinearSize_holds :
    intersectingFamilyFullCoverLinearSize := by
  obtain ⟨N, hn⟩ := prime_sizes
  obtain ⟨C, hc⟩ := large_family
  refine ⟨max C (2 ^ (2 * N)), fun n h ↦ ?_⟩
  by_cases ha : N ≤ n
  · obtain ⟨P, Q, M, rfl, hp, hP, hl, hu, hg, hm⟩ := hn n ha
    obtain ⟨B⟩ := exists_blocks hp hP (by omega) hg hm
    obtain ⟨F, hF, hf⟩ := hc P Q hP hl hu B
    exact ⟨F, hF, hf.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
  · obtain ⟨F, hF, hf⟩ := finite_case N n h (by omega)
    exact ⟨F, hF, hf.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

end MathlibExt.Combinatorics.ErdosLovaszCoverFamilyErdosProblem21Wanted

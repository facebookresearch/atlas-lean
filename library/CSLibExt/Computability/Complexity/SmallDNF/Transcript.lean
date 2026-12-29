/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.SmallDNF.Cubes
import Mathlib.Data.Finset.Max

/-!
# Recovering queried coordinates from a completed word

Order the short certificates on one side of a function once and for all, on the parent
cube. Satisfying the first compatible certificate makes its full support visible without
knowing which coordinates were free. Inside a batch the decoder restores the simulated
answers. Between batches it restores the actual answers of a branch instead.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.SmallDNF

open Finset

variable {n w k : ℕ} {S A : Finset (Fin n)} {x z : Fin n → Bool}

private lemma cross (h : A ⊆ S) (hz : z ∈ cube S x) :
    ∃ y ∈ cube (S \ A) x, z ∈ cube A y := by
  have he : S \ (S \ A) = A := by
    ext i
    simp only [mem_sdiff]
    specialize @h i
    tauto
  simpa only [he] using (cube_split (A := S \ A) sdiff_subset).mp hz

/-- The rule `read` returns at most `w` coordinates for each word. On any `cube S x ⊆ V`
where `f` is nonconstant, there exist a nonempty `J ⊆ S` and a word `v ∈ cube S x` such that
`read y` contains `J` for every `y ∈ cube (S \ J) v`. -/
structure Guide (V : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) (w : ℕ) where
  read : (Fin n → Bool) → Finset (Fin n)
  size : ∀ y, #(read y) ≤ w
  step : ∀ {S x}, cube S x ⊆ V → (¬ ∀ y ∈ cube S x, f y = f x) →
    ∃ J ⊆ S, J.Nonempty ∧ ∃ v ∈ cube S x, ∀ y ∈ cube (S \ J) v, J ⊆ read y

variable {V : Finset (Fin n → Bool)} {f : (Fin n → Bool) → Bool}

/-- If every word in `V` with output `b` has a certificate of size at most `w` on `V`,
then there exists a guide of width `w` for `f` on `V`. -/
theorem Side.guide {b : Bool} (hf : Side V f w b) : Nonempty (Guide V f w) := by
  classical
  let P := V.filter fun t => f t = b
  have cert (t : Fin n → Bool) : ∃ T : Finset (Fin n), #T ≤ w ∧
      (t ∈ P → ∀ y ∈ V, (∀ i ∈ T, y i = t i) → f y = b) := by
    by_cases ht : t ∈ P
    · obtain ⟨h₁, h₂⟩ := mem_filter.mp ht
      obtain ⟨T, hT, h⟩ := hf t h₁ h₂
      exact ⟨T, hT, fun _ => h⟩
    · exact ⟨∅, by simp, fun he => (ht he).elim⟩
  choose T hT force using cert
  let rank := Fintype.equivFin (Fin n → Bool)
  let hits (y : Fin n → Bool) := P.filter fun t => ∀ i ∈ T t, y i = t i
  have least (y : Fin n → Bool) : ∃ t, (hits y).Nonempty → t ∈ hits y ∧
      ∀ u ∈ hits y, rank t ≤ rank u := by
    by_cases hy : (hits y).Nonempty
    · obtain ⟨t, ht, h⟩ := exists_min_image _ rank hy
      exact ⟨t, fun _ => ⟨ht, h⟩⟩
    · exact ⟨y, fun h => (hy h).elim⟩
  choose first hfirst using least
  refine ⟨⟨fun y => T (first y), fun y => hT _, ?_⟩⟩
  intro S x hV hvar
  let viable := P.filter fun t => ∃ y ∈ cube S x, t ∈ hits y
  have exists_b : ∃ y ∈ cube S x, f y = b := by
    by_contra! he
    exact hvar fun y hy => by
      have h₁ := he y hy
      have h₂ := he x self_mem_cube
      cases b <;> simp at h₁ h₂ <;> exact h₁.trans h₂.symm
  have hv : viable.Nonempty := by
    obtain ⟨y, hy, he⟩ := exists_b
    have hp : y ∈ P := mem_filter.mpr ⟨hV hy, he⟩
    exact ⟨y, mem_filter.mpr ⟨hp, y, hy, mem_filter.mpr ⟨hp, fun _ _ => rfl⟩⟩⟩
  obtain ⟨t, ht, hmin⟩ := exists_min_image _ rank hv
  obtain ⟨hp, v, hv, hmatch⟩ := mem_filter.mp ht
  let J := S ∩ T t
  have agree (y) (hy : y ∈ cube (S \ J) v) : ∀ i ∈ T t, y i = t i := by
    intro i hi
    have h : i ∉ S \ J := fun he =>
      (mem_sdiff.mp he).2 (mem_inter.mpr ⟨(mem_sdiff.mp he).1, hi⟩)
    exact (mem_cube.mp hy i h).trans ((mem_filter.mp hmatch).2 i hi)
  have hJ : J.Nonempty := by
    by_contra h
    have he : J = ∅ := not_nonempty_iff_eq_empty.mp h
    have same (y) (hy : y ∈ cube S x) : f y = b := by
      apply force t hp y (hV hy)
      exact agree y (by rw [he, sdiff_empty]; exact cube_subset le_rfl (cube_symm hv) hy)
    exact hvar fun y hy => (same y hy).trans (same x self_mem_cube).symm
  refine ⟨J, inter_subset_left, hJ, v, hv, ?_⟩
  intro y hy
  have hty : t ∈ hits y := mem_filter.mpr ⟨hp, agree y hy⟩
  obtain ⟨hfy, hle⟩ := hfirst y ⟨t, hty⟩
  have hge := hmin (first y) (mem_filter.mpr ⟨(mem_filter.mp hfy).1,
    y, cube_subset sdiff_subset hv hy, hfy⟩)
  have he := rank.injective (le_antisymm (hle t hty) hge)
  rw [he]
  exact inter_subset_right

/-- At any word `y` the empty set is a batch. Each further step chooses a nonempty
`J ⊆ read y`, changes only bits in `J` to get `z`, and joins `J` to a batch decoded at `z`
that is disjoint from `J`. -/
inductive Batch (read : (Fin n → Bool) → Finset (Fin n)) :
    (Fin n → Bool) → Finset (Fin n) → Prop where
  | nil (y) : Batch read y ∅
  | cons {y z J A} : J.Nonempty → J ⊆ read y → z ∈ cube J y →
      Batch read z A → Disjoint J A → Batch read y (J ∪ A)

private lemma simulate (g : Guide V f w) (hV : cube S x ⊆ V)
    (hard : ∀ T : Finset (Fin n), #T ≤ k →
      ¬ ∀ y ∈ cube S x, (∀ i ∈ T, y i = x i) → f y = f x)
    (R : Finset (Fin n)) (hR : R ⊆ S) :
    ∃ A ⊆ R, k < #(S \ R) + #A ∧ ∀ z ∈ cube R x, ∃ y ∈ cube A z, Batch g.read y A := by
  by_cases hc : k < #(S \ R)
  · exact ⟨∅, empty_subset _, by simpa, fun z _ => ⟨z, self_mem_cube, .nil _⟩⟩
  have hvar : ¬ ∀ y ∈ cube R x, f y = f x := by
    intro h
    apply hard _ (le_of_not_gt hc)
    intro y hy ha
    exact h y (mem_cube.mpr fun i hi => by
      by_cases hs : i ∈ S
      · exact ha i (mem_sdiff.mpr ⟨hs, hi⟩)
      · exact mem_cube.mp hy i hs)
  obtain ⟨J, hj, hn, v, hv, hg⟩ := g.step ((cube_subset hR self_mem_cube).trans hV) hvar
  have hcard := card_sdiff_of_subset hj
  have hpos := card_pos.mpr hn
  have hjr := card_le_card hj
  obtain ⟨A, ha, hk, hrec⟩ := simulate g hV hard (R \ J) (sdiff_subset.trans hR)
  have hd : Disjoint J A := disjoint_left.mpr fun _ hi hi' => (mem_sdiff.mp (ha hi')).2 hi
  refine ⟨J ∪ A, union_subset hj (ha.trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint hd, card_sdiff_of_subset hR]
    rw [card_sdiff_of_subset (sdiff_subset.trans hR)] at hk
    have := card_le_card hR
    omega
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := cross hj hz
    obtain ⟨u, hu, hb⟩ := hrec t ht
    have hur := cube_subset (ha.trans sdiff_subset) (cube_subset sdiff_subset self_mem_cube ht) hu
    obtain ⟨y, hy, huy⟩ := cross hj (cube_subset le_rfl (cube_symm hv) hur)
    refine ⟨y, mem_cube.mpr ?_, .cons hn (hg y hy) huy hb hd⟩
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := not_or.mp (mt mem_union.mpr hi)
    exact (mem_cube.mp huy i hi₁).symm.trans
      ((mem_cube.mp hu i hi₂).trans (mem_cube.mp hzt i hi₁).symm)
termination_by #R
decreasing_by omega

/-- Given a guide for `f` on `V`, suppose `cube S x ⊆ V` and `f` is not `Easy` there at
width `k`. There is a fixed `A ⊆ S` with `#A > k` such that for every `z ∈ cube S x` some
`y ∈ cube A z` decodes to the batch `A` using the guide. -/
theorem Guide.batch (g : Guide V f w) (hV : cube S x ⊆ V) (h : ¬ Easy (cube S x) f k) :
    ∃ A ⊆ S, k < #A ∧ ∀ z ∈ cube S x, ∃ y ∈ cube A z, Batch g.read y A := by
  unfold Easy Side at h
  push Not at h
  obtain ⟨b, u, hu, hb, hard⟩ := h
  have he : cube S u = cube S x := Subset.antisymm (cube_subset le_rfl hu)
    (cube_subset le_rfl (cube_symm hu))
  rw [← he] at hard hV ⊢
  have hh : ∀ T : Finset (Fin n), #T ≤ k →
      ¬ ∀ y ∈ cube S u, (∀ i ∈ T, y i = u i) → f y = f u := by
    intro T ht hcert
    obtain ⟨y, hy, ha, hne⟩ := hard T ht
    exact hne ((hcert y hy ha).trans hb)
  simpa using simulate g hV hh S le_rfl

end Cslib.Complexity.Classes.SmallDNF

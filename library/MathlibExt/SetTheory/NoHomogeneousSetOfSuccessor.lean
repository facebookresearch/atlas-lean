/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation
import Mathlib.SetTheory.Cardinal.Regular

/-!
# No homogeneous set of successor cardinality

`not_partitionRelation_two_power_of_aleph0_le` rules out the two-colour partition
relations for pairs on both the power set and the successor cardinal.
-/

@[expose] public section

open Cardinal

namespace MathlibExt.SetTheory.InfinitaryCombinatoricsWanted

universe u

section Helpers

open Set Order
open scoped Ordinal

variable {ι α : Type u} [LinearOrder α]

-- A family of fewer than cof α many eventual equalities holds on a common tail.
private theorem common_tail (f : α → Set ι) (h : #ι < cof α) (s : Set ι)
    (hs : ∀ i ∈ s, ∃ a, ∀ x ≥ a, ∀ y ≥ a, i ∈ f x ↔ i ∈ f y) :
    ∃ a, ∀ x ≥ a, ∀ y ≥ a, ∀ i ∈ s, i ∈ f x ↔ i ∈ f y := by
  choose b hb using fun i : s ↦ hs i i.property
  have hn : ¬ IsCofinal (range b) := fun hc ↦
    h.not_ge ((cof_le hc).trans (mk_range_le.trans (mk_set_le s)))
  obtain ⟨a, ha⟩ := not_isCofinal_iff.mp hn
  refine ⟨a, fun x hx y hy i hi ↦ ?_⟩
  have hi' := (ha _ (mem_range_self (⟨i, hi⟩ : s))).le
  exact hb ⟨i, hi⟩ x (hi'.trans hx) y (hi'.trans hy)

variable [LinearOrder ι]

-- Once earlier coordinates stabilize, the next bit can change in only one direction.
private theorem no_long_sequence [WellFoundedLT ι] [NoMaxOrder α]
    (f : α → Set ι) (hf : Function.Injective f) (h : #ι < cof α) (p : Prop)
    (hm : ∀ x y, x < y → ∀ i, (∀ j < i, j ∈ f x ↔ j ∈ f y) →
      ¬ (i ∈ f x ↔ i ∈ f y) → (i ∈ f x ↔ p)) : False := by
  have stable (i : ι) : ∃ a, ∀ x ≥ a, ∀ y ≥ a, i ∈ f x ↔ i ∈ f y := by
    refine WellFounded.induction (C := fun j ↦ ∃ a, ∀ x ≥ a, ∀ y ≥ a, j ∈ f x ↔ j ∈ f y)
      wellFounded_lt i ?_
    intro i ih
    obtain ⟨a, ha⟩ := common_tail f h (Iio i) ih
    by_cases hp : ∀ x ≥ a, i ∈ f x ↔ p
    · exact ⟨a, fun x hx y hy ↦ (hp x hx).trans (hp y hy).symm⟩
    obtain ⟨b, hb⟩ := not_forall.mp hp
    obtain ⟨hb, hbp⟩ := not_forall.mp hb
    have he (x) (hx : b ≤ x) : i ∈ f b ↔ i ∈ f x := by
      rcases hx.eq_or_lt with rfl | hbx
      · rfl
      by_contra hn
      exact hbp (hm b x hbx i (ha b hb x (hb.trans hx)) hn)
    exact ⟨b, fun x hx y hy ↦ (he x hx).symm.trans (he y hy)⟩
  obtain ⟨a, ha⟩ := common_tail f h univ (fun i _ ↦ stable i)
  obtain ⟨b, hb⟩ := exists_gt a
  exact hb.ne (hf (Set.ext fun i ↦ ha a le_rfl b hb.le i (mem_univ i)))

private def forward (f : α → Set ι) (s : Set α) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x < y ∧ ∃ i, (∀ j < i, j ∈ f x ↔ j ∈ f y) ∧ i ∈ f x ∧ i ∉ f y

private theorem forward_pair (f : α → Set ι) {x y : α} (hxy : x < y) (i : ι)
    (he : ∀ j < i, j ∈ f x ↔ j ∈ f y) (hd : ¬ (i ∈ f x ↔ i ∈ f y)) :
    i ∈ f x ↔ forward f {x, y} := by
  refine ⟨fun hx ↦ ⟨x, by simp, y, by simp, hxy, i, he, hx,
    fun hy ↦ hd (iff_of_true hx hy)⟩, ?_⟩
  rintro ⟨a, ha, b, hb, hab, j, hj, h₁, h₂⟩
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (lt_irrefl _ hab).elim
  · rcases lt_trichotomy j i with h | rfl | h
    · exact (h₂ ((he j h).mp h₁)).elim
    · exact h₁
    · exact (hd (hj i h)).elim
  · exact (hxy.not_gt hab).elim
  · exact (lt_irrefl _ hab).elim

private theorem negative_arrow {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hμ : μ ≤ 2 ^ κ) :
    ¬ MetaMathlibExt.PartitionRelation μ 2 2 (fun _ ↦ succ κ) := by
  intro hr
  obtain ⟨f⟩ : Nonempty (μ.ord.ToType ↪ Set κ.ord.ToType) :=
    Cardinal.le_def _ _ |>.mp (by simpa [mk_set] using hμ)
  obtain ⟨d⟩ : Nonempty (ULift.{u} Prop ≃ (2 : Cardinal.{u}).ord.ToType) :=
    Cardinal.eq.mp (by simp)
  obtain ⟨p, H, hH, hm⟩ :=
    (MetaMathlibExt.partitionRelation_iff_forall_coloring
      (X := μ.ord.ToType) (by simp) d).mp hr |>.2.2 fun s ↦ ⟨forward f s.val⟩
  -- Enumerate the first κ⁺ elements of H in their inherited well-order.
  have ht : typeLT (succ κ).ord.ToType ≤ typeLT H := by
    rw [Ordinal.type_toType, ← show #H = succ κ from hH]
    exact ord_le_type _
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp ht
  let := Cardinal.noMaxOrder (hκ.trans (le_succ κ))
  refine no_long_sequence (fun x ↦ f (e x).val)
    (f.injective.comp (Subtype.val_injective.comp e.injective)) ?_ p.down ?_
  · rw [mk_ord_toType, Ordinal.cof_toType, (isRegular_succ hκ).cof_ord]
    exact lt_succ _
  intro x y hxy i he hd
  have hlt : (e x).val < (e y).val := e.map_rel_iff.mpr hxy
  have hsize : #({(e x).val, (e y).val} : Set μ.ord.ToType) = 2 := by
    rw [mk_insert (by simpa using hlt.ne), mk_singleton, one_add_one_eq_two]
  have hc := hm ⟨_, hsize⟩ (insert_subset (e x).property (singleton_subset_iff.mpr (e y).property))
  exact (forward_pair f hlt i he hd).trans (Iff.of_eq (congrArg ULift.down hc))

end Helpers

/-- **No homogeneous set of successor cardinality.** For every infinite cardinal `κ`, there is
a two-colouring of the two-element subsets of `2 ^ κ` with no homogeneous set of cardinality
`Order.succ κ`: `2 ^ κ ↛ (κ⁺, κ⁺)²`. Consequently `κ⁺ ↛ (κ⁺, κ⁺)²`; taking `κ = ℵ₀` gives
`ℵ₁ ↛ (ℵ₁)²₂`, so Ramsey's theorem for pairs fails at `ℵ₁`.
Infinitude and Cantor's theorem ensure that the parameters of both negative partition relations
are admissible.

Source: J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder, July 22, 2024,
Chapter 24, Theorem 24.5 (using Theorem 21.5) and Corollary 24.6,
http://euclid.colorado.edu/~monkd/full.pdf. -/
public theorem not_partitionRelation_two_power_of_aleph0_le
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (¬ MetaMathlibExt.PartitionRelation ((2 : Cardinal.{u}) ^ κ) 2 2
      (fun _ ↦ Order.succ κ)) ∧
    (¬ MetaMathlibExt.PartitionRelation (Order.succ κ) 2 2 (fun _ ↦ Order.succ κ))
    := by
  exact ⟨negative_arrow hκ le_rfl, negative_arrow hκ (Order.succ_le_of_lt (cantor κ))⟩

end MathlibExt.SetTheory.InfinitaryCombinatoricsWanted

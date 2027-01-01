/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PushoutI

/-!
# Relators with at most two syllables

A relator consisting of an infinite-order element from each factor can be killed by identifying
their cyclic subgroups with opposite generators. Both factors inject into this amalgamated product.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod

private theorem normalClosure_ne_top_of_detects {G H : Type*} [Group G] [Group H]
    (f : G →* H) {w t : G} (hw : f w = 1) (ht : f t ≠ 1) :
    Subgroup.normalClosure {w} ≠ ⊤ := by
  intro h
  have hle : Subgroup.normalClosure {w} ≤ f.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hw)
  exact ht (hle (h ▸ Subgroup.mem_top t))

/-- Identifying the cyclic subgroups of two infinite-order letters kills their product without
killing either copy of the group. -/
public theorem normalClosure_pair_ne_top {A : Type*} [Group A] (a b : A)
    (ha : ¬ IsOfFinOrder a) (hb : ¬ IsOfFinOrder b) :
    Subgroup.normalClosure {(inl a * inr b : A ∗ A)} ≠ ⊤ := by
  let letter : Bool → A := fun i ↦ if i then b⁻¹ else a
  let φ (i : Bool) : Multiplicative ℤ →* A := zpowersHom A (letter i)
  have hi (i : Bool) : Function.Injective (φ i) := by
    have h : ¬ IsOfFinOrder (letter i) := by
      cases i <;> simp [letter, ha, hb, isOfFinOrder_inv_iff]
    exact (injective_zpow_iff_not_isOfFinOrder.mpr h).comp Multiplicative.toAdd.injective
  let j := Monoid.PushoutI.of (φ := φ)
  have he : j false a = j true b⁻¹ := by
    simpa [φ, letter, j, zpowersHom_apply] using
      (Monoid.PushoutI.of_apply_eq_base φ false (Multiplicative.ofAdd (1 : ℤ))).trans
        (Monoid.PushoutI.of_apply_eq_base φ true (Multiplicative.ofAdd (1 : ℤ))).symm
  apply normalClosure_ne_top_of_detects (lift (j false) (j true)) (t := inl a)
  · simp [he]
  · simp only [lift_apply_inl]
    intro h
    have h₁ : a = 1 := Monoid.PushoutI.of_injective hi false (h.trans (map_one _).symm)
    exact ha (h₁ ▸ IsOfFinOrder.one)

/-- In a right-ordered group a nonidentity element has infinite order: its powers form a
strictly increasing or strictly decreasing sequence. -/
public theorem infinite_order_of_right_order {A : Type*} [Group A] [LinearOrder A]
    (ho : ∀ x y c : A, x ≤ y → x * c ≤ y * c) {a : A} (ha : a ≠ 1) : ¬ IsOfFinOrder a := by
  have hs (c : A) : StrictMono (· * c) := (show Monotone (· * c) from fun _ _ h ↦ ho _ _ c h)
    |>.strictMono_of_injective (mul_left_injective c)
  apply not_isOfFinOrder_of_injective_pow
  rcases lt_or_gt_of_ne ha with h | h
  · apply StrictAnti.injective
    apply strictAnti_nat_of_succ_lt
    intro n
    simpa only [pow_succ', one_mul] using hs (a ^ n) h
  · apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro n
    simpa only [pow_succ', one_mul] using hs (a ^ n) h

/-- In the free product of two copies of a nontrivial right-ordered group, no conjugate of a
power of a word of syllable length at most two normally generates. -/
public theorem normalClosure_short_ne_top {A : Type*} [Group A] [Nontrivial A] [LinearOrder A]
    (ho : ∀ x y c : A, x ≤ y → x * c ≤ y * c) (a b : A) (t : A ∗ A) (n : ℤ) :
    Subgroup.normalClosure {t * (inl a * inr b) ^ n * t⁻¹} ≠ ⊤ := by
  let w : A ∗ A := inl a * inr b
  let N := Subgroup.normalClosure {w}
  have hN : N ≠ ⊤ := by
    obtain ⟨c, hc⟩ := exists_ne (1 : A)
    by_cases ha : a = 1
    · exact normalClosure_ne_top_of_detects fst (t := inl c) (by simp [w, ha]) (by simpa)
    by_cases hb : b = 1
    · exact normalClosure_ne_top_of_detects snd (t := inr c) (by simp [w, hb]) (by simpa)
    exact normalClosure_pair_ne_top a b (infinite_order_of_right_order ho ha)
      (infinite_order_of_right_order ho hb)
  have hw : w ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton w)
  have hle : Subgroup.normalClosure {t * w ^ n * t⁻¹} ≤ N :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr
      (Subgroup.normalClosure_normal.conj_mem _ (N.zpow_mem hw n) t))
  exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hN)).ne

end MathlibExt.GroupTheory.WiegoldNormalRank

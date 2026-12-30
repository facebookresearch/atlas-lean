/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Lower bounds for weighted choices without replacement

An elementary symmetric sum counts unordered distinct choices; a power of the sum of the
weights counts ordered choices with repetitions. Removing one point at a time makes the
loss from requiring distinct choices explicit.
-/

open Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem sum_products_containing {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ)
    (r : ℕ) {p : α} (hp : p ∈ S) :
    (∑ t ∈ S.powersetCard (r + 1) with p ∈ t, ∏ x ∈ t, w x) =
      w p * ∑ u ∈ (S.erase p).powersetCard r, ∏ x ∈ u, w x := by
  classical
  let A := (S.erase p).powersetCard r
  have hnot {u : Finset α} (hu : u ∈ A) : p ∉ u := fun h ↦
    Finset.notMem_erase _ _ ((mem_powersetCard.mp hu).1 h)
  have hmap : A.image (insert p) = (S.powersetCard (r + 1)).filter (p ∈ ·) := by
    ext t
    constructor
    · rintro ht
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp (hs.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem (hnot hu), hc]⟩, mem_insert_self _ _⟩
    · intro ht
      obtain ⟨hcard, hpt⟩ := mem_filter.mp ht
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hcard
      refine mem_image.mpr ⟨t.erase p, mem_powersetCard.mpr ⟨erase_subset_erase _ hs, ?_⟩,
        insert_erase hpt⟩
      rw [card_erase_of_mem hpt, hc, Nat.add_sub_cancel]
  rw [← hmap, sum_image, mul_sum]
  · exact sum_congr rfl fun u hu ↦ prod_insert (hnot hu)
  · intro u hu v hv huv
    simpa only [erase_insert (hnot hu), erase_insert (hnot hv)] using congrArg (·.erase p) huv

/-- Summing the weight of a distinguished point times the degree-`r` elementary symmetric
sum on the other points counts each product on `r + 1` distinct points `r + 1` times. -/
public theorem sum_distinguished_products {α : Type*} [DecidableEq α] (S : Finset α)
    (w : α → ℝ) (r : ℕ) :
    (∑ p ∈ S, w p * ∑ u ∈ (S.erase p).powersetCard r, ∏ x ∈ u, w x) =
      ((r + 1 : ℕ) : ℝ) * ∑ t ∈ S.powersetCard (r + 1), ∏ x ∈ t, w x := by
  classical
  calc
    _ = ∑ p ∈ S, ∑ t ∈ S.powersetCard (r + 1) with p ∈ t, ∏ x ∈ t, w x :=
      sum_congr rfl fun p hp ↦ (sum_products_containing S w r hp).symm
    _ = ∑ t ∈ S.powersetCard (r + 1), ∑ p ∈ S with p ∈ t, ∏ x ∈ t, w x := by
      simp_rw [sum_filter]
      rw [sum_comm]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht ↦ ?_
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
      rw [filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, nsmul_eq_mul, hc]

/-- If all weights on `S` lie in `[0,u]` and their sum is at least `c + r*u` for `c,u ≥ 0`,
then the sum of products on `r`-element subsets of `S` is at least `c^r / r!`. -/
public theorem pow_le_factorial_mul_sum_distinct_products {α : Type*}
    (r : ℕ) (S : Finset α) (w : α → ℝ) {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ u) (hm : c + r * u ≤ ∑ p ∈ S, w p) :
    c ^ r ≤ (r.factorial : ℝ) * ∑ t ∈ S.powersetCard r, ∏ p ∈ t, w p := by
  classical
  induction r generalizing S with
  | zero => simp
  | succ r ih =>
    have hm' : c + r * u + u ≤ ∑ p ∈ S, w p := by
      simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc] using hm
    have htot : c ≤ ∑ p ∈ S, w p := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hu]
    calc
      c ^ (r + 1) = c * c ^ r := pow_succ' c r
      _ ≤ (∑ p ∈ S, w p) * c ^ r := mul_le_mul_of_nonneg_right htot (pow_nonneg hc _)
      _ = ∑ p ∈ S, w p * c ^ r := sum_mul ..
      _ ≤ ∑ p ∈ S, w p * (r.factorial * ∑ s ∈ (S.erase p).powersetCard r, ∏ a ∈ s, w a) := by
        refine sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (ih (S.erase p)
          (fun a ha ↦ hw a (mem_of_mem_erase ha)) ?_) (hw p hp).1
        linarith [S.sum_erase_add w hp, (hw p hp).2]
      _ = r.factorial * ∑ p ∈ S, w p * ∑ s ∈ (S.erase p).powersetCard r, ∏ a ∈ s, w a := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ mul_left_comm ..
      _ = _ := by rw [sum_distinguished_products, Nat.factorial_succ, Nat.cast_mul]; ring

end MathlibExt.NumberTheory.CrootUnitFractions

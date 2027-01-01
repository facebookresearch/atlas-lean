/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-! # Counting product representations across dilations -/

namespace MathlibExt.Combinatorics.RealSumProductExponentWanted

open Finset
open scoped Pointwise

/-- For finite real sets `X` and `P`, the weight of `a` counts pairs `x ∈ X`, `u ∈ P`
such that `a / u ∈ {x} * P⁻¹`, with division and inversion in `ℝ`. -/
@[expose] public noncomputable def productWeight (X P : Finset ℝ) (a : ℝ) : ℕ :=
  ∑ x ∈ X, (P.filter fun u => a / u ∈ {x} * P⁻¹).card

private lemma factors_le_dilated (P Q : Finset ℝ) (hQP : Q ⊆ P)
    (a r : ℝ) (hr : r ≠ 0) :
    ((Q⁻¹).filter fun t => r / t ∈ Q).card ≤
      (P.filter fun u => a / u ∈ {r * a} * P⁻¹).card := by
  refine card_le_card_of_injOn Inv.inv ?_ inv_injective.injOn
  intro t ht
  obtain ⟨ht, hrt⟩ := mem_filter.mp ht
  have htP : t⁻¹ ∈ P := hQP (by simpa using inv_mem_inv ht)
  refine mem_filter.mpr ⟨htP, mem_mul.mpr
    ⟨_, mem_singleton_self _, _, inv_mem_inv (hQP hrt), ?_⟩⟩
  rw [inv_div, div_inv_eq_mul]
  field_simp

/-- Let `X, P, Q, R` be finite real sets with `Q ⊆ P`. If `a ≠ 0` and each
`r ∈ R` is nonzero, has `r * a ∈ X` and has at least `T` choices of `t ∈ Q⁻¹` with
`r / t ∈ Q`, then the weight of `a` for `X, P` is at least `|R| T`. -/
public theorem card_mul_le_productWeight (X P Q R : Finset ℝ) (hQP : Q ⊆ P)
    (a : ℝ) (ha : a ≠ 0) (h : ∀ r ∈ R, r ≠ 0 ∧ r * a ∈ X)
    (T : ℝ) (hT : ∀ r ∈ R, T ≤ (((Q⁻¹).filter fun t => r / t ∈ Q).card : ℝ)) :
    (R.card : ℝ) * T ≤ productWeight X P a := by
  let f (x : ℝ) := (P.filter fun u => a / u ∈ {x} * P⁻¹).card
  have hinj : Set.InjOn (fun r : ℝ => r * a) R := (mul_left_injective₀ ha).injOn
  calc
    _ = ∑ _r ∈ R, T := by simp
    _ ≤ ∑ r ∈ R, (f (r * a) : ℝ) := sum_le_sum fun r hr => (hT r hr).trans
      (Nat.cast_le.mpr (factors_le_dilated P Q hQP a r (h r hr).1))
    _ = ((∑ x ∈ R.image (· * a), f x : ℕ) : ℝ) := by rw [sum_image hinj, Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr fun r hr => (h r hr).2) (fun _ _ _ => Nat.zero_le _))

/-- For finite real sets `X, P, D, B, H`, suppose each `a ∈ H` has weight at least `T`
for `X, P`. If for every `x ∈ X` at most `C` triples `a ∈ H`, `b ∈ B`, `u ∈ P` satisfy
`a - b ∈ D` and `a / u ∈ {x} * P⁻¹`, then `T` times the number of pairs `a ∈ H`, `b ∈ B`
with `a - b ∈ D` is at most `|X| C`. -/
public theorem weighted_difference_count (X P D B H : Finset ℝ) (C T : ℝ)
    (hw : ∀ a ∈ H, T ≤ (productWeight X P a : ℝ))
    (hu : ∀ x ∈ X, ∑ e ∈ ((H ×ˢ B).filter fun e => e.1 - e.2 ∈ D),
      ((P.filter fun u => e.1 / u ∈ {x} * P⁻¹).card : ℝ) ≤ C) :
    T * ∑ d ∈ D, (((H ×ˢ B).filter fun e => e.1 - e.2 = d).card : ℝ) ≤ X.card * C := by
  let E := (H ×ˢ B).filter fun e => e.1 - e.2 ∈ D
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter (H ×ˢ B) D (fun e => e.1 - e.2)]
  have h : T * (E.card : ℝ) ≤ ∑ e ∈ E, ∑ x ∈ X,
      ((P.filter fun u => e.1 / u ∈ {x} * P⁻¹).card : ℝ) := by
    calc
      _ = ∑ _e ∈ E, T := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun e he => ?_
        simpa only [productWeight, Nat.cast_sum] using
          hw e.1 (mem_product.mp (mem_filter.mp he).1).1
  rw [sum_comm] at h
  simpa using h.trans (sum_le_sum hu)

end MathlibExt.Combinatorics.RealSumProductExponentWanted

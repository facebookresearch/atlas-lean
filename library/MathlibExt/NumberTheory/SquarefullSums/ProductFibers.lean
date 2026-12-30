/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.SupportHeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weight of the pairs giving one integer

The first support determines the second once the product is fixed.
There are at most two choices per prime in the union. Each occurrence
of a prime carries a factor of one half in the weight.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset

/-- Multiply the products of two finite supports, counting common factors twice. -/
def pairValue (z : Finset ℕ × Finset ℕ) : ℕ := (∏ q ∈ z.1, q) * ∏ q ∈ z.2, q

variable {z : Finset ℕ × Finset ℕ}

/-- A pair of prime supports has positive value, and its union is precisely
the prime support of that value by `Nat.primeFactors_prod` and
`Nat.primeFactors_mul`. -/
theorem pair_factors (h : ∀ q ∈ z.1 ∪ z.2, q.Prime) :
    0 < pairValue z ∧ (pairValue z).primeFactors = z.1 ∪ z.2 := by
  have hu : ∀ q ∈ z.1, q.Prime := fun q hq => h q (mem_union_left _ hq)
  have hv : ∀ q ∈ z.2, q.Prime := fun q hq => h q (mem_union_right _ hq)
  have h₁ : 0 < ∏ q ∈ z.1, q := prod_pos fun q hq => (hu q hq).pos
  have h₂ : 0 < ∏ q ∈ z.2, q := prod_pos fun q hq => (hv q hq).pos
  exact ⟨mul_pos h₁ h₂, by rw [pairValue, Nat.primeFactors_mul h₁.ne' h₂.ne',
    Nat.primeFactors_prod hu, Nat.primeFactors_prod hv]⟩

private theorem pair_bound (h : ∀ q ∈ z.1 ∪ z.2, q.Prime) :
    weight z.1 * weight z.2 ≤ (pairValue z : ℝ)⁻¹ / 2 ^ #(pairValue z).primeFactors := by
  have he : weight z.1 * weight z.2 = (pairValue z : ℝ)⁻¹ / 2 ^ (#z.1 + #z.2) := by
    simp only [pairValue, Nat.cast_mul, Nat.cast_prod, weight, prod_div_distrib, prod_const_one,
      prod_mul_distrib, prod_const, pow_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he, (pair_factors h).2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (card_union_le _ _))

variable {G : Finset (Finset ℕ × Finset ℕ)}

private theorem fiber_bound (hg : ∀ z ∈ G, ∀ q ∈ z.1 ∪ z.2, q.Prime) (n : ℕ) :
    ∑ z ∈ G with pairValue z = n, weight z.1 * weight z.2 ≤ (n : ℝ)⁻¹ := by
  let H := G.filter fun z => pairValue z = n
  have hcard : #H ≤ 2 ^ #n.primeFactors := by
    rw [← card_powerset]
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      obtain ⟨h, rfl⟩ := mem_filter.mp hz
      rw [mem_coe, mem_powerset, (pair_factors (hg z h)).2]
      exact subset_union_left
    · rintro ⟨U, V⟩ hu ⟨U', V'⟩ hv (he : U = U')
      subst U'
      obtain ⟨hu, hn⟩ := mem_filter.mp hu
      obtain ⟨hv, hn'⟩ := mem_filter.mp hv
      have hp : 0 < ∏ q ∈ U, q := prod_pos fun q hq =>
        (hg _ hu q (mem_union_left _ hq)).pos
      have hV : ∏ q ∈ V, q = ∏ q ∈ V', q := Nat.mul_left_cancel hp (hn.trans hn'.symm)
      have hv₁ : ∀ q ∈ V, q.Prime := fun q hq => hg _ hu q (mem_union_right _ hq)
      have hv₂ : ∀ q ∈ V', q.Prime := fun q hq => hg _ hv q (mem_union_right _ hq)
      have he' := congrArg Nat.primeFactors hV
      rw [Nat.primeFactors_prod hv₁, Nat.primeFactors_prod hv₂] at he'
      exact Prod.ext rfl he'
  refine (sum_le_card_nsmul H _ ((n : ℝ)⁻¹ / 2 ^ #n.primeFactors) ?_).trans ?_
  · intro z hz
    obtain ⟨h, rfl⟩ := mem_filter.mp hz
    exact pair_bound (hg z h)
  rw [nsmul_eq_mul]
  have hc : (#H : ℝ) ≤ 2 ^ #n.primeFactors := by exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

/-- For any finite family of ordered pairs of prime supports, the total
weight is bounded by the sum of reciprocals of the distinct products. -/
theorem pairs_le_reciprocals (hg : ∀ z ∈ G, ∀ q ∈ z.1 ∪ z.2, q.Prime) :
    ∑ z ∈ G, weight z.1 * weight z.2 ≤ ∑ n ∈ G.image pairValue, (n : ℝ)⁻¹ := by
  rw [← sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem pairValue hz)]
  exact sum_le_sum fun n _ => fiber_bound hg n

end MathlibExt.NumberTheory.SquarefullSums

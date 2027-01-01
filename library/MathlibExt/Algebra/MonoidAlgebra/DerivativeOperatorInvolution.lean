/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Abel

/-!
# Kolyvagin's derivative operator and an inverting involution

Let `R` be a ring (not necessarily commutative) and `Δ` a division monoid (for example a group) with
elements `σ` and `τ` such that `σ^{ℓ+1} = 1` and `τ σ τ⁻¹ = σ⁻¹`. With `D⁰ = ∑_{i=1}^{ℓ} i σⁱ`
(Kolyvagin's derivative operator) and `Tr = ∑_{i=0}^{ℓ} σⁱ`, the group ring `R[Δ]` satisfies

`τ D⁰ = -σ D⁰ τ + ℓ Tr τ`

(`MonoidAlgebra.of_mul_sum_Icc_smul_pow_eq_neg_add`). When `σ` has order exactly `ℓ + 1`, `Tr` is
the sum of the elements of the cyclic group `⟨σ⟩`.

Gross prints the identity, for a general solution `D_ℓ` of `(σ - 1) D_ℓ = ℓ + 1 - Tr`, as
`τ D_ℓ = -σ D_ℓ τ + k Tr` with `k = ℓ` for `D⁰`; for `D⁰` the computation gives the last term as
`ℓ Tr τ`, which is the form proved here. Gross's setting, the group `Δ = Gal(K_n/K)` with
coefficients in `ℤ`, is the special case of a group `Δ` and `R = ℤ`.

## Proof

As `σ σ^ℓ = 1`, `σ` is invertible with inverse `σ⁻¹ = σ^ℓ`, and `τ σ τ⁻¹ = σ⁻¹` gives
`τ σ = σ⁻¹ τ`.
Since `τ σⁱ = σ^{-i} τ = σ^{ℓ+1-i} τ`, both `τ D⁰` and `σ D⁰ τ` are combinations of the elements
`σʲ τ`. Reflecting the index in the first sum, the paired terms at index `j` contribute
`(ℓ - j) + j = ℓ` times `σ^{j+1} τ` for `0 ≤ j ≤ ℓ`, and `σ^{ℓ+1} τ = τ`; the powers `σ^{j+1}`
need not be distinct.

## References

* B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic*
  (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991,
  235–256: proof of Proposition 5.4, p. 244, with `τ σ τ⁻¹ = σ⁻¹` on `Gal(K_n/K)`, p. 238.
-/

@[expose] public section

open Finset

namespace MonoidAlgebra

variable {R : Type*} [Ring R] {Δ : Type*} [DivisionMonoid Δ]

/-- **Kolyvagin's derivative operator under an inverting involution.** Let `R` be a ring (not
necessarily commutative), `Δ` a division monoid (for example a group), `ℓ` a natural number and
`σ, τ ∈ Δ` with `σ ^ (ℓ + 1) = 1` and `τ σ τ⁻¹ = σ⁻¹`. In the group ring `R[Δ]`, with
`D⁰ = ∑_{i=1}^{ℓ} i σⁱ` and `Tr = ∑_{i=0}^{ℓ} σⁱ`,
`τ D⁰ = -(σ D⁰ τ) + ℓ • (Tr τ)`.

Neither `τ ^ 2 = 1`, nor `ℓ ≥ 1`, nor that `σ` has order exactly `ℓ + 1` is assumed. The case of
a group `Δ` and a commutative ring `R` (Gross's setting has `R = ℤ`) is a special case. -/
theorem of_mul_sum_Icc_smul_pow_eq_neg_add {σ τ : Δ} {ℓ : ℕ} (hσ : σ ^ (ℓ + 1) = 1)
    (hτ : τ * σ * τ⁻¹ = σ⁻¹) :
    of R Δ τ * ∑ i ∈ Icc 1 ℓ, (i : R) • of R Δ (σ ^ i) =
      -(of R Δ σ * (∑ i ∈ Icc 1 ℓ, (i : R) • of R Δ (σ ^ i)) * of R Δ τ) +
        (ℓ : R) • ((∑ i ∈ range (ℓ + 1), of R Δ (σ ^ i)) * of R Δ τ) := by
  set b : ℕ → MonoidAlgebra R Δ := fun j => of R Δ (σ ^ j * τ) with hb
  -- `σ` is a unit with two-sided inverse `σ⁻¹`
  have hσσ : σ * σ ^ ℓ = 1 := by rw [← pow_succ', hσ]
  have hσinv : σ⁻¹ = σ ^ ℓ := inv_eq_of_mul_eq_one_right hσσ
  have hσl : σ⁻¹ * σ = 1 := by rw [hσinv, ← pow_succ, hσ]
  -- `τ σ = σ⁻¹ τ`: invert `hτ`, then `σ⁻¹ τ σ⁻¹` is a left inverse of `τ⁻¹`, hence equals `τ`
  have hτ' : τ * σ⁻¹ * τ⁻¹ = σ := by
    have := congrArg (·⁻¹) hτ
    simpa [mul_inv_rev, inv_inv, mul_assoc] using this
  have hx : σ⁻¹ * τ * σ⁻¹ * τ⁻¹ = 1 := by
    have h := hτ'
    simp only [mul_assoc] at h ⊢
    rw [h, hσl]
  have hx' : σ⁻¹ * τ * σ⁻¹ = τ := inv_injective (inv_eq_of_mul_eq_one_right hx)
  have hsemi : τ * σ = σ⁻¹ * τ :=
    calc τ * σ = σ⁻¹ * τ * σ⁻¹ * σ := by rw [hx']
      _ = σ⁻¹ * τ := by rw [mul_assoc (σ⁻¹ * τ), hσl, mul_one]
  -- `τ σⁱ = σ^{ℓ+1-i} τ` for `i ≤ ℓ + 1`
  have hconj : ∀ i, i ≤ ℓ + 1 → τ * σ ^ i = σ ^ (ℓ + 1 - i) * τ := fun i hi => by
    have h1 : τ * σ ^ i = σ⁻¹ ^ i * τ := (SemiconjBy.pow_right hsemi i).eq
    have h2 : σ ^ (ℓ + 1 - i) = σ⁻¹ ^ i := by
      rw [inv_pow]
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← pow_add, Nat.add_sub_cancel' hi, hσ]
    rw [h2, h1]
  have hIcc : ∀ f : ℕ → MonoidAlgebra R Δ,
      ∑ i ∈ Icc 1 ℓ, (i : R) • f i = ∑ i ∈ range (ℓ + 1), (i : R) • f i := fun f => by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_smul, add_zero,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  -- `τ D⁰` as a combination of the `σʲ τ`
  have hL : of R Δ τ * ∑ i ∈ Icc 1 ℓ, (i : R) • of R Δ (σ ^ i) =
      ∑ j ∈ range (ℓ + 1), (((ℓ - j : ℕ) : R)) • b (j + 1) := by
    rw [hIcc, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < ℓ + 1 := Finset.mem_range.mp hj
    simp only [Nat.cast_smul_eq_nsmul]
    rw [mul_smul_comm, ← map_mul, hconj _ (by omega), Nat.add_sub_cancel,
      show ℓ + 1 - (ℓ - j) = j + 1 by omega]
  -- `σ D⁰ τ` as a combination of the `σʲ τ`
  have hR : of R Δ σ * (∑ i ∈ Icc 1 ℓ, (i : R) • of R Δ (σ ^ i)) * of R Δ τ =
      ∑ j ∈ range (ℓ + 1), (j : R) • b (j + 1) := by
    rw [hIcc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_smul_eq_nsmul]
    rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, ← pow_succ']
  -- `Tr τ` as the sum of the `σʲ τ`
  have hT : (∑ i ∈ range (ℓ + 1), of R Δ (σ ^ i)) * of R Δ τ = ∑ j ∈ range (ℓ + 1), b j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [← map_mul]
  have hshift : ∑ j ∈ range (ℓ + 1), b (j + 1) = ∑ j ∈ range (ℓ + 1), b j := by
    have h1 := Finset.sum_range_succ' b (ℓ + 1)
    have h2 := Finset.sum_range_succ b (ℓ + 1)
    have hlast : b (ℓ + 1) = b 0 := by simp only [hb, hσ, pow_zero]
    rw [hlast] at h2
    exact add_right_cancel (h1.symm.trans h2)
  rw [eq_neg_add_iff_add_eq, hL, hR, hT, ← Finset.sum_add_distrib, ← hshift, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < ℓ + 1 := Finset.mem_range.mp hj
  rw [← add_smul, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]

end MonoidAlgebra

end

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products with primes chosen from two disjoint sets

The two selected supports can be recovered by intersecting the prime factors of their
product with each allowed set. Thus reciprocal mass multiplies without overcounting.
-/

open Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

private def pack (v : Finset ℕ × Finset ℕ) : ℕ := ∏ p ∈ v.1 ∪ v.2, p

private theorem pack_factors {A B : Finset ℕ} {r s : ℕ} {v : Finset ℕ × Finset ℕ}
    (hprime : ∀ p ∈ A ∪ B, p.Prime) (hv : v ∈ (A.powersetCard r) ×ˢ (B.powersetCard s)) :
    (pack v).primeFactors = v.1 ∪ v.2 := by
  obtain ⟨hu, hv⟩ := mem_product.mp hv
  exact Nat.primeFactors_prod fun p hp ↦ hprime p
    (union_subset_union (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1 hp)

private theorem pack_injOn {A B : Finset ℕ} {r s : ℕ} (hAB : Disjoint A B)
    (hprime : ∀ p ∈ A ∪ B, p.Prime) :
    Set.InjOn pack (↑((A.powersetCard r) ×ˢ (B.powersetCard s)) : Set (Finset ℕ × Finset ℕ)) := by
  have recover (v) (hv : v ∈ (A.powersetCard r) ×ˢ (B.powersetCard s)) :
      (pack v).primeFactors ∩ A = v.1 ∧ (pack v).primeFactors ∩ B = v.2 := by
    rw [pack_factors hprime hv]
    obtain ⟨ha, hb⟩ := mem_product.mp hv
    have hs := (mem_powersetCard.mp ha).1
    have ht := (mem_powersetCard.mp hb).1
    have h₁ := Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hs)
    have h₂ := Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left ht)
    simp only [union_inter_distrib_right, inter_eq_left.mpr hs, inter_eq_left.mpr ht, h₁, h₂,
      union_empty, empty_union, and_self]
  intro u hu v hv heq
  obtain ⟨hua, hub⟩ := recover u hu
  rw [heq] at hua hub
  exact Prod.ext (hua.symm.trans (recover v hv).1) (hub.symm.trans (recover v hv).2)

/-- For disjoint sets `A,B` of primes, choosing `r` primes from `A` and `s` from `B` gives a
squarefree family whose reciprocal mass is the product of the two elementary symmetric sums.
Every denominator has exactly the chosen supports as its prime factors. -/
public theorem exists_mixed_squarefree_family {A B : Finset ℕ} (r s : ℕ) (hAB : Disjoint A B)
    (hprime : ∀ p ∈ A ∪ B, p.Prime) :
    ∃ F : Finset ℕ, (∀ n ∈ F, Squarefree n ∧ ∃ u ∈ A.powersetCard r, ∃ v ∈ B.powersetCard s,
        n.primeFactors = u ∪ v ∧ n = (∏ p ∈ u, p) * ∏ p ∈ v, p) ∧
      (∑ n ∈ F, (n : ℝ)⁻¹) = (∑ u ∈ A.powersetCard r, ∏ p ∈ u, (p : ℝ)⁻¹) *
        ∑ v ∈ B.powersetCard s, ∏ p ∈ v, (p : ℝ)⁻¹ := by
  let T := (A.powersetCard r) ×ˢ (B.powersetCard s)
  have hmul (v) (hv : v ∈ T) : pack v = (∏ p ∈ v.1, p) * ∏ p ∈ v.2, p :=
    prod_union (hAB.mono (mem_powersetCard.mp (mem_product.mp hv).1).1
      (mem_powersetCard.mp (mem_product.mp hv).2).1)
  refine ⟨T.image pack, ?_, ?_⟩
  · intro n hn
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
    have hf := pack_factors hprime hv
    have hs := Nat.squarefree_prod_primeFactors (pack v)
    rw [hf] at hs
    exact ⟨hs, v.1, (mem_product.mp hv).1, v.2, (mem_product.mp hv).2, hf, hmul v hv⟩
  · rw [sum_image (pack_injOn hAB hprime), sum_mul_sum, sum_product]
    refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
    rw [hmul (a, b) (mem_product.mpr ⟨ha, hb⟩), Nat.cast_mul, Nat.cast_prod, Nat.cast_prod,
      mul_inv, prod_inv_distrib, prod_inv_distrib]

end MathlibExt.NumberTheory.CrootUnitFractions

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialLipSheafCofinitePrimes
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic

/-!
# Tests for locally integer polynomial functions on cofinite sets of primes

A quadratic, modified at the excluded prime `2`, glues across two proper cofinite patches.
Modifying its value at the retained prime `3` instead obstructs local polynomiality, despite
local polynomiality on the cofinite tail omitting that point.
-/

open MetaMathlibExt Polynomial

namespace MathlibExtTest.Algebra.LocallyIntegerPolynomialLipSheafCofinitePrimes

private def primeDomain : Set ℤ := {p | Prime p ∧ 0 < p ∧ p ≠ 2}

private def quadratic (x : ℤ) : ℤ := if x = 2 then 17 else x ^ 2 + x

private theorem domain_pairwise_coprime : primeDomain.Pairwise IsCoprime := by
  intro a ha b hb hab
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply (Nat.coprime_primes (Int.prime_iff_natAbs_prime.mp ha.1)
    (Int.prime_iff_natAbs_prime.mp hb.1)).mpr
  intro h
  apply hab
  simpa only [Int.natCast_natAbs, abs_of_pos ha.2.1, abs_of_pos hb.2.1] using
    congrArg (fun n : ℕ ↦ (n : ℤ)) h

private theorem domain_cofinite : ({p : ℤ | Prime p ∧ 0 < p} \ primeDomain).Finite := by
  refine (Set.finite_singleton (2 : ℤ)).subset ?_
  rintro p ⟨hp, h⟩
  change p = 2
  by_contra hp2
  exact h ⟨hp.1, hp.2, hp2⟩

private theorem patch_cofinite (b : ℤ) :
    ({p : ℤ | Prime p ∧ 0 < p} \ (primeDomain \ {b})).Finite := by
  refine (domain_cofinite.union (Set.finite_singleton b)).subset ?_
  rintro p ⟨hp, h⟩
  by_cases hU : p ∈ primeDomain
  · right
    by_contra hb
    exact h ⟨hU, hb⟩
  · exact Or.inl ⟨hp, hU⟩

private theorem quadratic_lip (W : Set ℤ) (hW : W ⊆ primeDomain) :
    W.domRestrict quadratic ∈ lipSubring W := by
  have h : W.domRestrict quadratic =
      (polynomialToLIP W (X ^ 2 + X) : W → ℤ) := by
    funext x
    simp [Set.domRestrict, quadratic, (hW x.property).2.2]
  rw [h]
  exact (polynomialToLIP W (X ^ 2 + X)).property

private theorem global_to_local :
    ∀ a ∈ primeDomain, ∃ W ⊆ primeDomain, a ∈ W ∧
      ({p : ℤ | Prime p ∧ 0 < p} \ W).Finite ∧
      W.domRestrict quadratic ∈ lipSubring W :=
  (lip_sheaf_cofinite_primes primeDomain domain_pairwise_coprime domain_cofinite quadratic).mpr
    (quadratic_lip primeDomain Set.Subset.rfl)

private theorem local_to_global : primeDomain.domRestrict quadratic ∈ lipSubring primeDomain := by
  apply (lip_sheaf_cofinite_primes primeDomain domain_pairwise_coprime domain_cofinite quadratic).mp
  intro a ha
  by_cases ha3 : a = 3
  · refine ⟨primeDomain \ {5}, Set.sdiff_subset, ⟨ha, ?_⟩,
      patch_cofinite 5, quadratic_lip _ Set.sdiff_subset⟩
    simp [ha3]
  · exact ⟨primeDomain \ {3}, Set.sdiff_subset, ⟨ha, by simpa using ha3⟩,
      patch_cofinite 3, quadratic_lip _ Set.sdiff_subset⟩

private def perturbed (x : ℤ) : ℤ := if x = 3 then x ^ 2 + x + 1 else x ^ 2 + x

private theorem tail_is_lip :
    (primeDomain \ {3}).domRestrict perturbed ∈ lipSubring (primeDomain \ {3}) := by
  have h : (primeDomain \ {3}).domRestrict perturbed =
      (polynomialToLIP (primeDomain \ {3}) (X ^ 2 + X) : ↥(primeDomain \ {3}) → ℤ) := by
    funext x
    have hx : (x : ℤ) ≠ 3 := by simpa using x.property.2
    simp [Set.domRestrict, perturbed, hx]
  rw [h]
  exact (polynomialToLIP (primeDomain \ {3}) (X ^ 2 + X)).property

private theorem retained_point_cannot_be_omitted :
    ¬ (∀ a ∈ primeDomain, ∃ W ⊆ primeDomain, a ∈ W ∧
      ({p : ℤ | Prime p ∧ 0 < p} \ W).Finite ∧
      W.domRestrict perturbed ∈ lipSubring W) := by
  intro hlocal
  have hf := (lip_sheaf_cofinite_primes primeDomain domain_pairwise_coprime domain_cofinite
    perturbed).mp hlocal
  let a : primeDomain := ⟨3, by norm_num [primeDomain, ← Nat.prime_iff_prime_int]; decide⟩
  let b : primeDomain := ⟨5, by norm_num [primeDomain, ← Nat.prime_iff_prime_int]; decide⟩
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf {a, b}
  have h3 : p.eval 3 = 13 := by simpa [a, Set.domRestrict, perturbed] using hp a (by simp)
  have h5 : p.eval 5 = 30 := by simpa [b, Set.domRestrict, perturbed] using hp b (by simp)
  have hd := Polynomial.sub_dvd_eval_sub (5 : ℤ) 3 p
  rw [h3, h5] at hd
  norm_num at hd

end MathlibExtTest.Algebra.LocallyIntegerPolynomialLipSheafCofinitePrimes

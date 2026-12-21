/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Finset.Max

/-!
# Anisotropic diagonal forms over a rational function field

Clear a common polynomial denominator. At the largest coordinate degree the coefficient
of twice that degree in the quadratic relation gives a nonzero isotropic vector over the
constant field. This works over finite fields as well as infinite ones.

## References

* P. L. Clark, *Quadratic forms over fields II: Structure of the Witt ring*, Proposition 17,
  pp. 7–8, <https://web.archive.org/web/20210313122055id_/http://alpha.math.uga.edu/~pete/quadraticforms2.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial

/-- **Diagonal isotropy descends from the rational function field.**
A diagonal quadratic form over a field $K$ has a nonzero isotropic vector over $K(t)$
if and only if it has one over $K$. In particular an anisotropic diagonal form remains
anisotropic after adjoining an indeterminate.

Source: P. L. Clark, *Quadratic forms over fields II: Structure of the Witt ring*,
Proposition 17, pp. 7–8, <https://web.archive.org/web/20210313122055id_/http://alpha.math.uga.edu/~pete/quadraticforms2.pdf>. The
coefficient proof and the unrestricted characteristic for diagonal forms are derived here. -/
public theorem diagonal_isotropy_ratFunc_iff {K ι : Type*} [Field K] [Fintype ι] (a : ι → K) :
    (∃ x : ι → RatFunc K, x ≠ 0 ∧ ∑ i, RatFunc.C (a i) * x i ^ 2 = 0) ↔
      ∃ y : ι → K, y ≠ 0 ∧ ∑ i, a i * y i ^ 2 = 0 := by
  classical
  constructor
  · rintro ⟨x,hx,hQ⟩
    obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors K[X]) x
    choose P hP using hs
    let φ := algebraMap K[X] (RatFunc K)
    have hφ := RatFunc.algebraMap_injective K
    have hspec (i) : φ (P i) = φ s.val * x i := by simpa [φ, Algebra.smul_def] using hP i
    have hS : φ s.val ≠ 0 := (map_ne_zero_iff φ hφ).mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.prop)
    have hpQ : ∑ i, C (a i) * P i ^ 2 = 0 := by
      apply hφ; change φ _ = φ 0; simp only [map_sum, map_mul, map_pow, map_zero, hspec]
      calc
        _ = φ s.val ^ 2 * (∑ i, RatFunc.C (a i) * x i ^ 2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [show φ (C (a i)) = RatFunc.C (a i) from rfl]; ring
        _ = _ := by rw [hQ,mul_zero]
    let T := Finset.univ.filter fun i ↦ P i ≠ 0
    have hT : T.Nonempty := by
      by_contra ht; apply hx; funext i
      have h₀ : P i = 0 := by by_contra h; exact ht ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      have h := hspec i; rw [h₀,map_zero,eq_comm,mul_eq_zero] at h; exact h.resolve_left hS
    obtain ⟨j,hj,hm⟩ := T.exists_max_image (fun i ↦ (P i).natDegree) hT
    let m := (P j).natDegree
    have hle (i) : (P i).natDegree ≤ m := by
      by_cases hi : P i = 0
      · simp [hi]
      · exact hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    refine ⟨fun i ↦ (P i).coeff m, fun he ↦ ?_, ?_⟩
    · have h := congrFun he j
      exact (leadingCoeff_ne_zero.mpr (Finset.mem_filter.mp hj).2) h
    · have h := congrArg (fun f : K[X] ↦ f.coeff (2*m)) hpQ
      simpa only [finsetSum_coeff, coeff_C_mul, coeff_pow_of_natDegree_le (hle _),
        coeff_zero] using h
  · rintro ⟨y,hy,hQ⟩
    refine ⟨fun i ↦ RatFunc.C (y i), fun he ↦ hy ?_, ?_⟩
    · ext i; exact RatFunc.C_injective (by simpa using congrFun he i)
    · simpa only [map_sum,map_mul,map_pow,map_zero] using congrArg (RatFunc.C (K := K)) hQ

end MathlibExt.NumberTheory

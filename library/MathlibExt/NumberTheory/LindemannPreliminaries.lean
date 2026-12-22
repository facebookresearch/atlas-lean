/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Integer polynomials and a factorial bound for the Lindemann theorems

Three facts that the proofs of the Hermite–Lindemann and Lindemann–Weierstrass theorems in
`MathlibExt.NumberTheory.Lindemann` and `MathlibExt.NumberTheory.LindemannWeierstrass` share:
a nonzero algebraic integer is a root of a monic integer polynomial with nonzero constant
coefficient, finitely many algebraic integers share such a polynomial, and a factorial
eventually dominates a geometric sequence along the primes.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Lindemann

/-- A nonzero algebraic integer is a root of a monic integer polynomial with nonzero constant
coefficient. -/
theorem exists_monic_coeff_zero_ne_zero_of_isIntegral (x : ℂ) (hx : x ≠ 0)
    (hint : IsIntegral ℤ x) :
    ∃ q : Polynomial ℤ, q.Monic ∧ q.coeff 0 ≠ 0 ∧ Polynomial.aeval x q = 0 := by
  obtain ⟨p, hpmonic, hpeval⟩ := hint
  have hp0 : p ≠ 0 := hpmonic.ne_zero
  obtain ⟨q, hq_eq, hq_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  have hX0 : (Polynomial.X - Polynomial.C (0 : ℤ)) = Polynomial.X := by simp
  rw [hX0] at hq_eq hq_ndvd
  have hXpow_monic : ((Polynomial.X : Polynomial ℤ) ^ Polynomial.rootMultiplicity 0 p).Monic :=
    Polynomial.monic_X_pow _
  have hq_monic : q.Monic := by
    have hprod_monic :
        ((Polynomial.X : Polynomial ℤ) ^ Polynomial.rootMultiplicity 0 p
          * q).Monic := by
      rw [← hq_eq]; exact hpmonic
    exact Polynomial.Monic.of_mul_monic_left hXpow_monic hprod_monic
  refine ⟨q, hq_monic, ?_, ?_⟩
  · intro hcoeff
    exact hq_ndvd (Polynomial.X_dvd_iff.mpr hcoeff)
  · have hpeval_a : Polynomial.aeval x p = 0 := hpeval
    have haeval : Polynomial.aeval x p = Polynomial.aeval x
        ((Polynomial.X : Polynomial ℤ) ^ Polynomial.rootMultiplicity 0 p * q) := by
      rw [← hq_eq]
    rw [map_mul, map_pow, Polynomial.aeval_X] at haeval
    rw [hpeval_a] at haeval
    have hxr : x ^ Polynomial.rootMultiplicity 0 p ≠ 0 := pow_ne_zero _ hx
    rcases mul_eq_zero.mp haeval.symm with h1 | h1
    · exact absurd h1 hxr
    · exact h1

open Classical in
/-- For finitely many algebraic integers, some monic integer polynomial with nonzero constant
term vanishes at each of them that is nonzero. -/
theorem exists_int_poly_eval_zero_ne_zero_of_isIntegral {ι : Type*}
    [Finite ι] (x : ι → ℂ) (hint : ∀ i, IsIntegral ℤ (x i)) :
    ∃ F : Polynomial ℤ, F.Monic ∧ Polynomial.eval 0 F ≠ 0 ∧
      ∀ i, x i ≠ 0 → Polynomial.aeval (x i) F = 0 := by
  have := Fintype.ofFinite ι
  have hex : ∀ i, ∃ q : Polynomial ℤ,
      q.Monic ∧ (x i ≠ 0 → q.coeff 0 ≠ 0 ∧ Polynomial.aeval (x i) q = 0) := by
    intro i
    by_cases hi : x i ≠ 0
    · obtain ⟨q, hqm, hq0, hqeval⟩ :=
        exists_monic_coeff_zero_ne_zero_of_isIntegral (x i) hi (hint i)
      exact ⟨q, hqm, fun _ => ⟨hq0, hqeval⟩⟩
    · exact ⟨1, Polynomial.monic_one, fun h => absurd h hi⟩
  choose Q hQm hQ using hex
  let s : Finset ι := Finset.univ.filter (fun i => x i ≠ 0)
  refine ⟨s.prod (fun i => Q i), ?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic s _ (fun i _ => hQm i)
  · rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    have h := (hQ i hne).1
    rwa [Polynomial.coeff_zero_eq_eval_zero] at h
  · intro i hi
    have himem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hQi : Polynomial.aeval (x i) (Q i) = 0 := (hQ i hi).2
    have hmap : Polynomial.aeval (x i) (s.prod (fun j => Q j))
        = s.prod (fun j => Polynomial.aeval (x i) (Q j)) := by
      rw [map_prod]
    rw [hmap]
    exact Finset.prod_eq_zero himem hQi

open Filter Topology in
/-- For real `C, W ≥ 0` and any `A`, some prime `p > A` has `W * C ^ p / (p - 1)! < 1`: the
factorial eventually dominates, as in Hermite's size argument. -/
theorem exists_prime_gt_mul_pow_div_factorial_lt_one (C : ℝ) (hC : 0 ≤ C)
    (W : ℝ) (hW : 0 ≤ W) (A : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ A < p ∧ W * C ^ p / ((p - 1).factorial : ℝ) < 1 := by
  have htend : Filter.Tendsto (fun n : ℕ => C ^ n / ((n.factorial : ℝ))) Filter.atTop (nhds 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop C
  have htendW : Filter.Tendsto (fun n : ℕ => W * C * (C ^ n / ((n.factorial : ℝ))))
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = W * C * 0 := by ring
    rw [h0]
    exact Filter.Tendsto.const_mul _ htend
  rw [Metric.tendsto_atTop] at htendW
  obtain ⟨N0, hN0⟩ := htendW 1 (by norm_num)
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (max N0 (A + 1) + 1)
  have hAle : A + 1 ≤ p := by
    have h1 : A + 1 ≤ max N0 (A + 1) := Nat.le_max_right _ _
    have h2 : max N0 (A + 1) ≤ p := by omega
    omega
  have hN0le : N0 ≤ p - 1 := by
    have h1 : N0 ≤ max N0 (A + 1) := Nat.le_max_left _ _
    have h2 : max N0 (A + 1) ≤ p - 1 := by omega
    omega
  refine ⟨p, hpprime, by omega, ?_⟩
  have hCeq : C ^ p = C * C ^ (p - 1) := by
    have hpeq : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hpeq, pow_succ']
  have hrewrite : W * C ^ p / (((p - 1).factorial : ℕ) : ℝ)
      = W * C * (C ^ (p - 1) / ((((p - 1).factorial : ℕ)) : ℝ)) := by
    rw [hCeq]; ring
  rw [hrewrite]
  have hnn : 0 ≤ W * C * (C ^ (p - 1) / ((((p - 1).factorial : ℕ)) : ℝ)) := by
    apply mul_nonneg (mul_nonneg hW hC)
    apply div_nonneg (pow_nonneg hC _)
    positivity
  have hmem := hN0 (p - 1) hN0le
  rw [dist_zero_right, Real.norm_of_nonneg hnn] at hmem
  exact hmem

end MathlibExt.NumberTheory.Lindemann

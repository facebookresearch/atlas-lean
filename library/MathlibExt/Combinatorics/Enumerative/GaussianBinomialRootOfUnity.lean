/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Gaussian binomial coefficients and q-commuting powers

The q-binomial expansion for elements satisfying `a * b = q • (b * a)` specializes
to `(a + b) ^ n = a ^ n + b ^ n` when `q` has order `n > 1`.

Adapted from the supporting lemmas in
`FormalizedPapers/Algebra/ShimizuSugitani2024/CoidealSubalgebras/Main.lean`
for Kenichi Shimizu and Rei Sugitani, *Coideal subalgebras of quantum SL₂ at roots of unity*,
arXiv:2410.10064.
-/

namespace MathlibExt
open MathlibExt

private theorem qPochFin_ne_zero_of_lt {k : Type*} [Field k] {q : k} {n m : ℕ}
    (hq : IsPrimitiveRoot q n) (hm : m < n) : qPochFin q m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr ?_
  exact (hq.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i)
    (lt_of_le_of_lt (Finset.mem_range.mp hi) hm)).symm

/-- The interior Gaussian binomial coefficients in row `n` vanish at a primitive
`n`th root of unity. -/
public theorem gaussBinom_eq_zero_of_isPrimitiveRoot {k : Type*} [Field k] {q : k} {n r : ℕ}
    (hn : 1 < n) (hq : IsPrimitiveRoot q n) (hr : 0 < r) (hrn : r < n) :
    gaussBinom q n r = 0 := by
  have hzero : qPochFin q n = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn))
    rw [qPochFin_succ, hq.pow_eq_one, sub_self, mul_zero]
  have hprod := gaussBinom_mul_qPochFin_mul_qPochFin q n r hrn.le
  rw [hzero, mul_assoc] at hprod
  exact (mul_eq_zero.mp hprod).resolve_right
    (mul_ne_zero (qPochFin_ne_zero_of_lt hq hrn)
      (qPochFin_ne_zero_of_lt hq (Nat.sub_lt (lt_trans hr hrn) hr)))

private theorem mul_pow_eq_pow_smul_of_mul_eq_smul_mul
    {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R] {a b : R} {q : k}
    (h : a * b = q • (b * a)) (n : ℕ) : a * b ^ n = q ^ n • (b ^ n * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h,
      mul_smul_comm, smul_smul, pow_succ, ← mul_assoc]

/-- The q-binomial expansion of `(a + b) ^ n` in ordered monomials `b ^ r * a ^ (n - r)`
when `a * b = q • (b * a)`. -/
public theorem add_pow_eq_sum_gaussBinom_smul_of_mul_eq_smul_mul
    {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R] {a b : R} {q : k}
    (h : a * b = q • (b * a)) (n : ℕ) :
    (a + b) ^ n = ∑ r ∈ Finset.range (n + 1), gaussBinom q n r • (b ^ r * a ^ (n - r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have ha (r : ℕ) (hr : r ∈ Finset.range (n + 1)) :
        a * (gaussBinom q n r • (b ^ r * a ^ (n - r))) =
          (q ^ r * gaussBinom q n r) • (b ^ r * a ^ (n + 1 - r)) := by
      have hrn := Finset.mem_range.mp hr
      rw [mul_smul_comm, ← mul_assoc, mul_pow_eq_pow_smul_of_mul_eq_smul_mul h r,
        smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ']
      rw [show n - r + 1 = n + 1 - r by omega, mul_comm]
    have hb (r : ℕ) : b * (gaussBinom q n r • (b ^ r * a ^ (n - r))) =
        gaussBinom q n r • (b ^ (r + 1) * a ^ (n - r)) := by
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ']
    rw [Finset.sum_congr rfl ha]
    simp_rw [hb]
    have hs : (∑ r ∈ Finset.range (n + 1),
        (q ^ r * gaussBinom q n r) • (b ^ r * a ^ (n + 1 - r))) =
        ∑ r ∈ Finset.range (n + 2),
          (q ^ r * gaussBinom q n r) • (b ^ r * a ^ (n + 1 - r)) := by
      rw [Finset.sum_range_succ (fun r =>
        (q ^ r * gaussBinom q n r) • (b ^ r * a ^ (n + 1 - r))) (n + 1)]
      simp [gaussBinom_eq_zero_of_lt q n (n + 1) (Nat.lt_succ_self n)]
    rw [hs, Finset.sum_range_succ' (fun r =>
      (q ^ r * gaussBinom q n r) • (b ^ r * a ^ (n + 1 - r))) (n + 1)]
    rw [Finset.sum_range_succ' (fun r =>
      gaussBinom q (n + 1) r • (b ^ r * a ^ (n + 1 - r))) (n + 1)]
    simp only [pow_zero, gaussBinom_zero_right, one_mul, one_smul, Nat.sub_zero,
      Nat.add_sub_add_right]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [← add_smul, gaussBinom_succ_succ, add_comm]

/-- When `a * b = q • (b * a)` and `q` is a primitive `n`th root of unity with `n > 1`,
the mixed terms in `(a + b) ^ n` vanish. -/
public theorem add_pow_eq_pow_add_pow_of_isPrimitiveRoot_of_mul_eq_smul_mul
    {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R] {a b : R} {q : k}
    {n : ℕ} (hn : 1 < n) (hq : IsPrimitiveRoot q n)
    (h : a * b = q • (b * a)) : (a + b) ^ n = a ^ n + b ^ n := by
  rw [add_pow_eq_sum_gaussBinom_smul_of_mul_eq_smul_mul h, Finset.sum_range_succ,
    gaussBinom_self, Nat.sub_self, pow_zero, mul_one, one_smul]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r hr hr0
    rw [gaussBinom_eq_zero_of_isPrimitiveRoot hn hq (Nat.pos_of_ne_zero hr0)
      (Finset.mem_range.mp hr), zero_smul]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (by omega))).elim

end MathlibExt

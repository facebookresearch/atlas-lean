/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import MathlibExt.NumberTheory.HurwitzQuaternionGreedy
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeQuaternionGreedyNeNormPreimage
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeSSupUpperDensityHurwitzGpFreeBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Squarefree norms and the lower density of the quaternion greedy set

This module proves `MetaMathlibExt.quaternionGreedy_squarefree_norm_and_lowerDensity`: the
quaternion greedy set contains every Hurwitz quaternion of squarefree norm, and its lower density
is at least `60 / (7 π² ζ(3))`.

The density bound counts Hurwitz quaternions of squarefree norm with the odd-divisor-sum formula.
The function `n ↦ μ(n)² σ_odd(n)` is the Dirichlet convolution of the identity with a multiplicative
function `v`, and an Euler product evaluates `∑ v(n) / n²` as `5 / (7 ζ(3))`.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Proposition 17.
-/

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)
set_option quotPrecheck false in
/-- `S(N)`: nonzero Hurwitz quaternions of norm at most `N`. -/
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)
set_option quotPrecheck false in
/-- `S(G)`: Hurwitz quaternions whose norm lies in `G ⊆ ℕ`. -/
local notation "𝐒ᴳ" G:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ ∃ n ∈ G, Quaternion.normSq q = ((n : ℕ) : ℚ)
set_option quotPrecheck false in
/-- The density ratio `|A ∩ S(N)| / |S(N)|`. -/
local notation "ρ" A:max N:max =>
  ((Set.ncard (A ∩ 𝐒 N) : ℝ) / (Set.ncard (𝐒 N) : ℝ))
set_option quotPrecheck false in
/-- `A ⊆ Q_Hur` contains no triple `(a, ar, ar²)` with `a, r ≠ 0` and `r` a non-unit. -/
local notation "GPFree" A:max => A ⊆ 𝐇 ∧ ∀ a ∈ 𝐇, ∀ r ∈ 𝐇, a ≠ 0 → r ≠ 0 →
  Quaternion.normSq r ≠ 1 → ¬ (a ∈ A ∧ a * r ∈ A ∧ a * r ^ 2 ∈ A)
set_option quotPrecheck false in
/-- Rankin's greedy set `G₃*(ℕ₊)`: positive integers whose prime valuations have no
ternary digit `2`. -/
local notation "𝐆ʳ" => Set.ofPred fun n : ℕ =>
  0 < n ∧ ∀ p : ℕ, p.Prime → 2 ∉ Nat.digits 3 (n.factorization p)
set_option quotPrecheck false in
/-- `Gq` is the quaternion greedy set `G₃*(Q_Hur ∖ {0})`, pinned by its defining recursion. -/
local notation "IsQuaternionGreedy" Gq:max => ∀ q : Quaternion ℚ, q ∈ Gq ↔
  (q ∈ 𝐇 ∧ q ≠ 0 ∧ ¬ ∃ a ∈ Gq, ∃ r ∈ 𝐇, r ≠ 0 ∧ Quaternion.normSq r ≠ 1 ∧
    a * r ∈ Gq ∧ q = a * r ^ 2)
set_option quotPrecheck false in
/-- `Q = U R²` for a unit `U ∈ Q_Hur` and some `R ∈ Q_Hur` of norm `r`. -/
local notation "IsUnitMulSq" Q:max r:max => ∃ U ∈ 𝐇, Quaternion.normSq U = 1 ∧
  ∃ R ∈ 𝐇, Quaternion.normSq R = ((r : ℕ) : ℚ) ∧ Q = U * R ^ 2

section Helpers

open ArithmeticFunction Finset Filter Topology
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- The identity on odd numbers, zero on even numbers. -/
private noncomputable def oddId : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then (n : ℝ) else 0, by simp⟩

private theorem oddId_apply (n : ℕ) : oddId n = if Odd n then (n : ℝ) else 0 := rfl

private theorem oddId_mult : oddId.IsMultiplicative := by
  refine ⟨by simp [oddId_apply], fun {m n} _ => ?_⟩
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [oddId_apply, Nat.odd_mul, hm, hn]

/-- The indicator of squarefree numbers. -/
private noncomputable def sqfInd : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n then 1 else 0, by simp⟩

private theorem sqfInd_apply (n : ℕ) : sqfInd n = if Squarefree n then 1 else 0 := rfl

private theorem sqfInd_mult : sqfInd.IsMultiplicative := by
  refine ⟨by simp [sqfInd_apply], fun {m n} hmn => ?_⟩
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;>
    simp [sqfInd_apply, Nat.squarefree_mul_iff, hm, hn, hmn]

/-- The sum of the odd divisors. -/
private noncomputable def oddSigma : ArithmeticFunction ℝ := oddId * (ζ : ArithmeticFunction ℝ)

private theorem oddSigma_mult : oddSigma.IsMultiplicative :=
  oddId_mult.mul isMultiplicative_zeta.natCast

/-- `μ(n)² σ_odd(n)`. -/
private noncomputable def sqfSigma : ArithmeticFunction ℝ := sqfInd.pmul oddSigma

private theorem sqfSigma_mult : sqfSigma.IsMultiplicative := sqfInd_mult.pmul oddSigma_mult

/-- `n ↦ μ(n) n`, the Dirichlet inverse of the identity. -/
private noncomputable def moebiusId : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ).pmul ((ArithmeticFunction.id : ArithmeticFunction ℕ) :
    ArithmeticFunction ℝ)

private theorem moebiusId_mult : moebiusId.IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul isMultiplicative_id.natCast

private theorem moebiusId_apply (n : ℕ) : moebiusId n = (μ n : ℝ) * n := by
  simp [moebiusId, pmul_apply, intCoe_apply, natCoe_apply]

/-- The correction factor `v` with `μ² σ_odd = id * v`. -/
private noncomputable def corr : ArithmeticFunction ℝ := sqfSigma * moebiusId

private theorem corr_mult : corr.IsMultiplicative := sqfSigma_mult.mul moebiusId_mult

private theorem id_mul_moebiusId :
    ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) * moebiusId = 1 := by
  ext n
  have key : (((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) *
      moebiusId) n = (n : ℝ) * (((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) n) := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx1, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : x.1 ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hx1
      exact hn hx1.symm
    rw [moebiusId_apply, natCoe_apply, natCoe_apply, zeta_apply, ite_eq_right h1, ← hx1]
    simp only [ArithmeticFunction.id_apply, intCoe_apply, Nat.cast_mul, Nat.cast_one]
    ring
  rw [key, coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply]
  split_ifs with h <;> simp [h]

private theorem sqfSigma_eq : sqfSigma =
    ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) * corr := by
  rw [corr, mul_left_comm, id_mul_moebiusId, mul_one]

private theorem oddSigma_prime {p : ℕ} (hp : p.Prime) :
    oddSigma p = if p = 2 then 1 else (p : ℝ) + 1 := by
  rw [oddSigma, coe_mul_zeta_apply, Nat.Prime.sum_divisors hp, oddId_apply, oddId_apply]
  rcases hp.eq_two_or_odd' with h | h
  · subst h
    norm_num
  · have h2 : p ≠ 2 := by
      rintro rfl
      exact absurd h (by decide)
    simp [h, h2]

private theorem sqfSigma_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    sqfSigma (p ^ i) = if i = 0 then 1 else if i = 1 then
      (if p = 2 then 1 else (p : ℝ) + 1) else 0 := by
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i
    · simp [sqfSigma_mult.map_one]
    · simp [sqfSigma, pmul_apply, sqfInd_apply, hp.squarefree, oddSigma_prime hp]
  · have hns : ¬ Squarefree (p ^ i) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      omega
    simp [sqfSigma, pmul_apply, sqfInd_apply, hns, show i ≠ 0 by omega, show i ≠ 1 by omega]

private theorem moebiusId_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    moebiusId (p ^ j) = if j = 0 then 1 else if j = 1 then -(p : ℝ) else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [moebiusId_mult.map_one]
  · rw [moebiusId_apply, moebius_apply_prime_pow hp hj.ne']
    by_cases h1 : j = 1
    · subst h1
      simp
    · simp [h1, hj.ne']

private theorem corr_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    corr (p ^ k) = if k = 0 then 1 else if k = 1 then
      (if p = 2 then 1 else (p : ℝ) + 1) - p else if k = 2 then
      -(p * (if p = 2 then 1 else (p : ℝ) + 1)) else 0 := by
  rw [corr, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => sqfSigma a * moebiusId b),
    Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ i ∈ Finset.range (k + 1), sqfSigma (p ^ i) * moebiusId (p ^ k / p ^ i) =
      sqfSigma (p ^ i) * moebiusId (p ^ (k - i)) := by
    intro i hi
    rw [Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]
  rw [Finset.sum_congr rfl hterm]
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;>
      simp [Finset.sum_range_succ, sqfSigma_prime_pow hp, moebiusId_prime_pow hp,
        moebiusId_mult.map_one] <;> ring_nf
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [sqfSigma_prime_pow hp, moebiusId_prime_pow hp]
    have := Finset.mem_range.mp hi
    rcases Nat.lt_or_ge i 2 with h | h
    · rw [ite_eq_right (by omega : k - i ≠ 0), ite_eq_right (by omega : k - i ≠ 1), mul_zero]
    · rw [ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1), zero_mul]

/-- `n ↦ 1 / n²`. -/
private noncomputable def invSq : ArithmeticFunction ℝ :=
  ⟨fun n => ((n : ℝ) ^ 2)⁻¹, by simp⟩

private theorem invSq_mult : invSq.IsMultiplicative := by
  refine ⟨by simp [invSq], fun {m n} _ => ?_⟩
  simp [invSq, mul_pow, mul_comm]

/-- `n ↦ v(n) / n²`. -/
private noncomputable def corrSq : ArithmeticFunction ℝ := corr.pmul invSq

private theorem corrSq_mult : corrSq.IsMultiplicative := corr_mult.pmul invSq_mult

private theorem corrSq_apply (n : ℕ) : corrSq n = corr n / (n : ℝ) ^ 2 := by
  rw [corrSq, pmul_apply, div_eq_mul_inv]
  rfl

private theorem corrSq_prime_pow_eq_zero {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 3 ≤ k) :
    corrSq (p ^ k) = 0 := by
  rw [corrSq_apply, corr_prime_pow hp, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), zero_div]

private theorem corrSq_local_bound {p : ℕ} (hp : p.Prime) :
    |corrSq p| + |corrSq (p ^ 2)| ≤ 3 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : corr p = (if p = 2 then 1 else (p : ℝ) + 1) - p := by
    simpa using corr_prime_pow hp 1
  have h2 : corr (p ^ 2) = -(p * (if p = 2 then 1 else (p : ℝ) + 1)) := by
    simpa using corr_prime_pow hp 2
  rw [corrSq_apply, corrSq_apply, h1, h2, Nat.cast_pow]
  by_cases h : p = 2
  · subst h
    norm_num
  · rw [ite_eq_right h, show (p : ℝ) + 1 - p = 1 by ring]
    have e1 : |1 / (p : ℝ) ^ 2| = 1 / (p : ℝ) ^ 2 := abs_of_pos (by positivity)
    have e2 : |-((p : ℝ) * (p + 1)) / ((p : ℝ) ^ 2) ^ 2| =
        (p : ℝ) * (p + 1) / ((p : ℝ) ^ 2) ^ 2 := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have h3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e3 : (p : ℝ) * (p + 1) / ((p : ℝ) ^ 2) ^ 2 ≤ 2 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [e1, e2]
    calc 1 / (p : ℝ) ^ 2 + (p : ℝ) * (p + 1) / ((p : ℝ) ^ 2) ^ 2
        ≤ 1 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 2 := by linarith
      _ = 3 / (p : ℝ) ^ 2 := by ring

private theorem corrSq_local_sum {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, corrSq (p ^ e) = if p = 2 then 5 / 8 else 1 - 1 / (p : ℝ) ^ 3 := by
  rw [tsum_eq_sum (s := Finset.range 3) (fun e he => corrSq_prime_pow_eq_zero hp
    (by simpa using he))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, corrSq_apply, corr_prime_pow hp]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases h : p = 2
  · subst h
    norm_num
  · simp [h]
    field_simp
    ring

/-- `n ↦ |v(n)| / n²`. -/
private noncomputable def corrSqAbs : ArithmeticFunction ℝ := ⟨fun n => |corrSq n|, by simp⟩

private theorem corrSqAbs_mult : corrSqAbs.IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · change |corrSq 1| = 1
    rw [corrSq_mult.map_one, abs_one]
  · change |corrSq (m * n)| = |corrSq m| * |corrSq n|
    rw [corrSq_mult.map_mul_of_coprime hmn, abs_mul]

private theorem summable_inv_sq : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr one_lt_two

private theorem corrSq_divisor_sum_le (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, |corrSq d| ≤ Real.exp (3 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) := by
  have hmul : (corrSqAbs * (ζ : ArithmeticFunction ℝ)).IsMultiplicative :=
    corrSqAbs_mult.mul isMultiplicative_zeta.natCast
  have hsum : ∑ d ∈ m.divisors, |corrSq d| = (corrSqAbs * (ζ : ArithmeticFunction ℝ)) m := by
    rw [coe_mul_zeta_apply]
    rfl
  have hnonneg : ∀ k : ℕ, 0 ≤ (corrSqAbs * (ζ : ArithmeticFunction ℝ)) k := by
    intro k
    rw [coe_mul_zeta_apply]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [hsum, hmul.multiplicative_factorization _ hm, Finsupp.prod]
  have hloc : ∀ p ∈ m.factorization.support,
      (corrSqAbs * (ζ : ArithmeticFunction ℝ)) (p ^ m.factorization p) ≤
        Real.exp (3 / (p : ℝ) ^ 2) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
    have hz : ∀ i ∈ Finset.range (m.factorization p + 4), i ∉ Finset.range 3 →
        corrSqAbs (p ^ i) = 0 := by
      intro i _ hi
      change |corrSq (p ^ i)| = 0
      rw [corrSq_prime_pow_eq_zero hpp (by simpa using hi), abs_zero]
    calc ∑ i ∈ Finset.range (m.factorization p + 1), corrSqAbs (p ^ i)
        ≤ ∑ i ∈ Finset.range (m.factorization p + 4), corrSqAbs (p ^ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
            (fun _ _ _ => abs_nonneg _)
      _ = ∑ i ∈ Finset.range 3, corrSqAbs (p ^ i) :=
          (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) hz).symm
      _ = 1 + (|corrSq p| + |corrSq (p ^ 2)|) := by
          change ∑ i ∈ Finset.range 3, |corrSq (p ^ i)| = _
          simp [Finset.sum_range_succ, corrSq_mult.map_one]
          ring
      _ ≤ 1 + 3 / (p : ℝ) ^ 2 := by linarith [corrSq_local_bound hpp]
      _ ≤ Real.exp (3 / (p : ℝ) ^ 2) := by linarith [Real.add_one_le_exp (3 / (p : ℝ) ^ 2)]
  calc ∏ p ∈ m.factorization.support, (corrSqAbs * (ζ : ArithmeticFunction ℝ))
        (p ^ m.factorization p)
      ≤ ∏ p ∈ m.factorization.support, Real.exp (3 / (p : ℝ) ^ 2) :=
        Finset.prod_le_prod₀ (fun p _ => hnonneg _) hloc
    _ = Real.exp (∑ p ∈ m.factorization.support, 3 / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (3 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) := by
        rw [Real.exp_le_exp]
        have h := summable_inv_sq.sum_le_tsum m.factorization.support
          (fun n _ => by positivity)
        calc ∑ p ∈ m.factorization.support, 3 / (p : ℝ) ^ 2
            = 3 * ∑ p ∈ m.factorization.support, 1 / (p : ℝ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              ring
          _ ≤ 3 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by linarith

private theorem corrSq_summable_abs : Summable (fun n => |corrSq n|) := by
  refine summable_of_sum_range_le (c := Real.exp (3 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2))
    (fun n => abs_nonneg _) (fun X => ?_)
  have hX : Nat.factorial X ≠ 0 := (Nat.factorial_pos X).ne'
  have hsub : ∑ n ∈ Finset.range X, |corrSq n| ≤
      ∑ n ∈ (Nat.factorial X).divisors, |corrSq n| := by
    calc ∑ n ∈ Finset.range X, |corrSq n|
        ≤ ∑ n ∈ insert 0 (Nat.factorial X).divisors, |corrSq n| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
            (fun _ _ _ => abs_nonneg _)
          rcases Nat.eq_zero_or_pos n with rfl | hpos
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Nat.mem_divisors.mpr ⟨?_, hX⟩)
            exact Nat.dvd_factorial hpos (by simp at hn; omega)
      _ = ∑ n ∈ (Nat.factorial X).divisors, |corrSq n| := by
          rw [Finset.sum_insert (by simp)]
          simp
  exact hsub.trans (corrSq_divisor_sum_le _ hX)

/-- `n ↦ 1 / n³` as a completely multiplicative function. -/
private noncomputable def invCube : ℕ →*₀ ℝ where
  toFun n := ((n : ℝ) ^ 3)⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    push_cast
    rw [mul_pow, mul_inv]

private theorem invCube_apply (n : ℕ) : invCube n = ((n : ℝ) ^ 3)⁻¹ := rfl

private theorem summable_invCube : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
  Real.summable_nat_pow_inv.mpr (by norm_num)

private theorem corrSq_tsum_mul_zeta3 :
    (∑' n : ℕ, corrSq n) * ∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹ = 5 / 7 := by
  have h1 := corrSq_mult.eulerProduct_hasProd
    (by simpa only [Real.norm_eq_abs] using corrSq_summable_abs)
  have h2 := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := invCube)
    (by
      simp only [invCube_apply, Real.norm_eq_abs]
      refine summable_invCube.congr fun n => ?_
      rw [abs_of_nonneg (by positivity)])
  have h3 := h1.mul h2
  simp only [invCube_apply] at h3
  have hsingle := hasProd_single (f := fun p : Nat.Primes =>
      (∑' e : ℕ, corrSq ((p : ℕ) ^ e)) * (1 - (((p : ℕ) : ℝ) ^ 3)⁻¹)⁻¹)
    (⟨2, Nat.prime_two⟩ : Nat.Primes) (fun p hp => by
      have hp2 : (p : ℕ) ≠ 2 := fun h => hp (Subtype.ext h)
      have hp3 : (1 : ℝ) < ((p : ℕ) : ℝ) ^ 3 := by
        have : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
        have h8 : (2 : ℝ) ^ 3 ≤ ((p : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
        linarith
      have hne : (1 : ℝ) - (((p : ℕ) : ℝ) ^ 3)⁻¹ ≠ 0 := by
        have : (((p : ℕ) : ℝ) ^ 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp3
        linarith
      rw [corrSq_local_sum p.prop, ite_eq_right hp2, one_div]
      exact mul_inv_cancel₀ hne)
  have hval : (∑' e : ℕ, corrSq (((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ) ^ e)) *
      (1 - ((((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ) : ℝ) ^ 3)⁻¹)⁻¹ = 5 / 7 := by
    rw [corrSq_local_sum Nat.prime_two]
    norm_num
  rw [hval] at hsingle
  exact h3.unique hsingle

private theorem sum_Ioc_eq_sum_range (g : ℕ → ℝ) (hg : g 0 = 0) (N : ℕ) :
    ∑ e ∈ Finset.Ioc 0 N, g e = ∑ e ∈ Finset.range (N + 1), g e := by
  induction N with
  | zero => simp [hg]
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih, Finset.sum_range_succ _ (N + 1)]

private theorem floor_div_bounds (N e : ℕ) (he : 0 < e) (heN : e ≤ N) :
    1 ≤ N / e ∧ ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / e ∧
      |((N / e : ℕ) : ℝ) ^ 2 - ((N : ℝ) / e) ^ 2| ≤ 2 * ((N : ℝ) / e) := by
  have h1 : 1 ≤ N / e := (Nat.one_le_div_iff he).mpr heN
  have hle : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / e := Nat.cast_div_le
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have hlt : (N : ℝ) / e < ((N / e : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hepos]
    have h : N < (N / e + 1) * e := (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_self _)
    exact_mod_cast h
  have hm0 : (0 : ℝ) ≤ ((N / e : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨h1, hle, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith
  · nlinarith

private theorem tendsto_dirichlet_sum (c K : ℝ) (hK : 0 ≤ K) (G : ℕ → ℝ)
    (hG : ∀ m : ℕ, 1 ≤ m → |G m - c * (m : ℝ) ^ 2| ≤ K * m) (a : ℕ → ℝ)
    (hs : Summable fun n => |a n / (n : ℝ) ^ 2|) :
    Tendsto (fun N : ℕ => (∑ e ∈ Finset.Ioc 0 N, a e * G (N / e)) / (N : ℝ) ^ 2) atTop
      (𝓝 (c * ∑' n : ℕ, a n / (n : ℝ) ^ 2)) := by
  set b : ℕ → ℝ := fun n => |a n / (n : ℝ) ^ 2| with hbdef
  set M : ℝ := K + 2 * |c| with hM
  have hM0 : 0 ≤ M := by positivity
  have hb0 : ∀ n, 0 ≤ b n := fun n => abs_nonneg _
  -- pointwise error bound
  have hpt : ∀ N e, e ∈ Finset.Ioc 0 N →
      |a e * G (N / e) - c * (N : ℝ) ^ 2 * (a e / (e : ℝ) ^ 2)| ≤ M * N * (e * b e) := by
    intro N e he
    obtain ⟨he0, heN⟩ := Finset.mem_Ioc.mp he
    obtain ⟨h1, hle, hsq⟩ := floor_div_bounds N e he0 heN
    have hepos : (0 : ℝ) < e := by exact_mod_cast he0
    have hx1 : 1 ≤ (N : ℝ) / e := by
      rw [le_div_iff₀ hepos, one_mul]
      exact_mod_cast heN
    have hG' := hG _ h1
    have key : a e * G (N / e) - c * (N : ℝ) ^ 2 * (a e / (e : ℝ) ^ 2) =
        a e * ((G (N / e) - c * ((N / e : ℕ) : ℝ) ^ 2) +
          c * (((N / e : ℕ) : ℝ) ^ 2 - ((N : ℝ) / e) ^ 2)) := by
      field_simp
      ring
    have hbnd : |(G (N / e) - c * ((N / e : ℕ) : ℝ) ^ 2) +
        c * (((N / e : ℕ) : ℝ) ^ 2 - ((N : ℝ) / e) ^ 2)| ≤ M * ((N : ℝ) / e) := by
      calc _ ≤ |G (N / e) - c * ((N / e : ℕ) : ℝ) ^ 2| +
            |c * (((N / e : ℕ) : ℝ) ^ 2 - ((N : ℝ) / e) ^ 2)| := abs_add_le _ _
        _ ≤ K * ((N / e : ℕ) : ℝ) + |c| * (2 * ((N : ℝ) / e)) := by
            rw [abs_mul]
            exact add_le_add hG' (mul_le_mul_of_nonneg_left hsq (abs_nonneg c))
        _ ≤ M * ((N : ℝ) / e) := by
            rw [hM]
            nlinarith [abs_nonneg c, mul_le_mul_of_nonneg_left hle hK]
    have hbe : (e : ℝ) * b e = |a e| / e := by
      simp only [hbdef, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (e : ℝ) ^ 2)]
      field_simp
    rw [key, abs_mul, hbe]
    calc |a e| * |(G (N / e) - c * ((N / e : ℕ) : ℝ) ^ 2) +
          c * (((N / e : ℕ) : ℝ) ^ 2 - ((N : ℝ) / e) ^ 2)|
        ≤ |a e| * (M * ((N : ℝ) / e)) := mul_le_mul_of_nonneg_left hbnd (abs_nonneg _)
      _ = M * N * (|a e| / e) := by ring
  -- the averaged error tends to zero (Tannery)
  set F : ℕ → ℕ → ℝ := fun N e => if e ≤ N then (e : ℝ) / N * b e else 0 with hF
  have htsum : ∀ N, ∑' e, F N e = (∑ e ∈ Finset.Ioc 0 N, (e : ℝ) * b e) / N := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun e he => by
        simp only [hF, Finset.mem_range, not_lt] at he ⊢
        rw [ite_eq_right (by omega)]),
      sum_Ioc_eq_sum_range (fun e => (e : ℝ) * b e) (by simp), Finset.sum_div]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [hF, Finset.mem_range] at he ⊢
    rw [ite_eq_left (by omega)]
    ring
  have htann : Tendsto (fun N => ∑' e, F N e) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun e => ?_) ?_
    · have h0 : Tendsto (fun N : ℕ => (e : ℝ) * b e / N) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop e] with N hN
      simp only [hF]
      rw [ite_eq_left hN]
      ring
    · refine Eventually.of_forall fun N e => ?_
      simp only [hF]
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hb0 e))]
        have hle : (e : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
        nlinarith [hb0 e]
      · simpa using hb0 e
  rw [tsum_zero] at htann
  simp only [htsum] at htann
  -- the partial sums of the main term
  have hsumm : Summable fun n => a n / (n : ℝ) ^ 2 := hs.of_abs
  have hpart : Tendsto (fun N : ℕ => ∑ e ∈ Finset.Ioc 0 N, a e / (e : ℝ) ^ 2) atTop
      (𝓝 (∑' n : ℕ, a n / (n : ℝ) ^ 2)) := by
    have h := hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun N => ?_
    simp only [Function.comp]
    rw [sum_Ioc_eq_sum_range (fun e => a e / (e : ℝ) ^ 2) (by simp)]
  have herr : Tendsto (fun N : ℕ => (∑ e ∈ Finset.Ioc 0 N, a e * G (N / e)) / (N : ℝ) ^ 2 -
      c * ∑ e ∈ Finset.Ioc 0 N, a e / (e : ℝ) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => M * ((∑ e ∈ Finset.Ioc 0 N, (e : ℝ) * b e) / N)) atTop
        (𝓝 0) := by simpa using htann.const_mul M
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hrw : (∑ e ∈ Finset.Ioc 0 N, a e * G (N / e)) / (N : ℝ) ^ 2 -
        c * ∑ e ∈ Finset.Ioc 0 N, a e / (e : ℝ) ^ 2 =
        (∑ e ∈ Finset.Ioc 0 N, (a e * G (N / e) - c * (N : ℝ) ^ 2 * (a e / (e : ℝ) ^ 2))) /
          (N : ℝ) ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      field_simp
    rw [hrw, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2),
      div_le_iff₀ (by positivity)]
    calc |∑ e ∈ Finset.Ioc 0 N, (a e * G (N / e) - c * (N : ℝ) ^ 2 * (a e / (e : ℝ) ^ 2))|
        ≤ ∑ e ∈ Finset.Ioc 0 N, |a e * G (N / e) - c * (N : ℝ) ^ 2 * (a e / (e : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Finset.Ioc 0 N, M * N * (e * b e) := Finset.sum_le_sum fun e he => hpt N e he
      _ = M * ((∑ e ∈ Finset.Ioc 0 N, (e : ℝ) * b e) / N) * (N : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
          field_simp
  have h := herr.add (hpart.const_mul c)
  simp only [zero_add] at h
  refine h.congr fun N => ?_
  ring

private theorem sum_Ioc_id (m : ℕ) : ∑ d ∈ Finset.Ioc 0 m, (d : ℝ) = (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), ih]
    push_cast
    ring

private theorem sum_Ioc_oddId (m : ℕ) :
    4 * ∑ d ∈ Finset.Ioc 0 m, oddId d = if Even m then (m : ℝ) ^ 2 else ((m : ℝ) + 1) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), mul_add, ih, oddId_apply]
    rcases Nat.even_or_odd m with h | h
    · have h1 : Odd (m + 1) := h.add_one
      have h2 : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr h1
      rw [ite_eq_left h, ite_eq_left h1, ite_eq_right h2]
      push_cast
      ring
    · have h1 : Even (m + 1) := h.add_one
      have h2 : ¬ Odd (m + 1) := Nat.not_odd_iff_even.mpr h1
      have h3 : ¬ Even m := Nat.not_even_iff_odd.mpr h
      rw [ite_eq_right h3, ite_eq_right h2, ite_eq_left h1]
      push_cast
      ring

private theorem tendsto_sqfSigma_sum :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Ioc 0 N, sqfSigma n) / (N : ℝ) ^ 2) atTop
      (𝓝 (1 / 2 * ∑' n : ℕ, corr n / (n : ℝ) ^ 2)) := by
  have hG : ∀ m : ℕ, 1 ≤ m →
      |∑ d ∈ Finset.Ioc 0 m, (d : ℝ) - 1 / 2 * (m : ℝ) ^ 2| ≤ 1 / 2 * (m : ℝ) := by
    intro m _
    rw [sum_Ioc_id, show (m : ℝ) * (m + 1) / 2 - 1 / 2 * (m : ℝ) ^ 2 = 1 / 2 * (m : ℝ) by ring,
      abs_of_nonneg (by positivity)]
  have hs : Summable fun n => |corr n / (n : ℝ) ^ 2| := by
    simpa only [corrSq_apply] using corrSq_summable_abs
  refine (tendsto_dirichlet_sum (1 / 2) (1 / 2) (by norm_num) _ hG corr hs).congr fun N => ?_
  congr 1
  rw [sqfSigma_eq, mul_comm, sum_Ioc_mul_eq_sum_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1

private theorem tendsto_oddSigma_sum :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Ioc 0 N, oddSigma n) / (N : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * (Real.pi ^ 2 / 6))) := by
  have hG : ∀ m : ℕ, 1 ≤ m →
      |∑ d ∈ Finset.Ioc 0 m, oddId d - 1 / 4 * (m : ℝ) ^ 2| ≤ 1 * (m : ℝ) := by
    intro m hm
    have h4 := sum_Ioc_oddId m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_le]
    split_ifs at h4 <;> constructor <;> nlinarith
  have hz : ∀ n : ℕ, (ζ : ArithmeticFunction ℝ) n / (n : ℝ) ^ 2 = 1 / (n : ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [natCoe_apply, zeta_apply, ite_eq_right hn.ne']
      simp
  have hs : Summable fun n => |(ζ : ArithmeticFunction ℝ) n / (n : ℝ) ^ 2| := by
    simp only [hz]
    refine summable_inv_sq.congr fun n => ?_
    rw [abs_of_nonneg (by positivity)]
  have h := tendsto_dirichlet_sum (1 / 4) 1 (by norm_num) _ hG _ hs
  simp only [hz, hasSum_zeta_two.tsum_eq] at h
  refine h.congr fun N => ?_
  congr 1
  rw [oddSigma, mul_comm, sum_Ioc_mul_eq_sum_sum]

/-- The fibre of Hurwitz quaternions of norm `n`. -/
private theorem card_fibre (n : ℕ) (hn : 0 < n) :
    ((Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = (n : ℚ)).ncard : ℝ) =
      24 * oddSigma n := by
  rw [card_hurwitz_norm_eq n hn, oddSigma, coe_mul_zeta_apply]
  push_cast
  rw [Finset.sum_filter]
  rfl

private theorem card_union (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) :
    (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ ∃ n ∈ s, Quaternion.normSq q = (n : ℚ)).Finite ∧
      ((Set.ofPred fun q : Quaternion ℚ =>
        q ∈ 𝐇 ∧ ∃ n ∈ s, Quaternion.normSq q = (n : ℚ)).ncard : ℝ) =
        ∑ n ∈ s, 24 * oddSigma n := by
  induction s using Finset.induction_on with
  | empty =>
    have he : (Set.ofPred fun q : Quaternion ℚ =>
        q ∈ 𝐇 ∧ ∃ n ∈ (∅ : Finset ℕ), Quaternion.normSq q = (n : ℚ)) = ∅ := by
      ext q
      simp
    rw [he]
    simp
  | insert a s ha ih =>
    obtain ⟨hfin, hcard⟩ := ih fun n hn => hs n (Finset.mem_insert_of_mem hn)
    have ha0 : 0 < a := hs a (Finset.mem_insert_self _ _)
    have hfa := card_fibre a ha0
    have hfa_fin : (Set.ofPred fun q : Quaternion ℚ =>
        q ∈ 𝐇 ∧ Quaternion.normSq q = (a : ℚ)).Finite := by
      apply Set.finite_of_ncard_pos
      have : (0 : ℝ) < 24 * oddSigma a := by
        rw [oddSigma, coe_mul_zeta_apply]
        have h1 : (1 : ℕ) ∈ a.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, ha0.ne'⟩
        have hle : oddId 1 ≤ ∑ d ∈ a.divisors, oddId d :=
          Finset.single_le_sum (fun d _ => by rw [oddId_apply]; split_ifs <;> positivity) h1
        have h1' : oddId 1 = 1 := by simp [oddId_apply]
        linarith
      rw [← hfa] at this
      exact_mod_cast this
    have hunion : (Set.ofPred fun q : Quaternion ℚ =>
        q ∈ 𝐇 ∧ ∃ n ∈ insert a s, Quaternion.normSq q = (n : ℚ)) =
        (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = (a : ℚ)) ∪
          (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ ∃ n ∈ s, Quaternion.normSq q = (n : ℚ)) := by
      ext q
      simp only [Set.mem_union, Set.mem_ofPred, Finset.mem_insert]
      constructor
      · rintro ⟨hq, n, hn | hn, hqn⟩
        · exact Or.inl ⟨hq, hn ▸ hqn⟩
        · exact Or.inr ⟨hq, n, hn, hqn⟩
      · rintro (⟨hq, hqn⟩ | ⟨hq, n, hn, hqn⟩)
        · exact ⟨hq, a, Or.inl rfl, hqn⟩
        · exact ⟨hq, n, Or.inr hn, hqn⟩
    have hdisj : Disjoint
        (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = (a : ℚ))
        (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ ∃ n ∈ s, Quaternion.normSq q = (n : ℚ)) := by
      rw [Set.disjoint_left]
      rintro q ⟨_, hqa⟩ ⟨_, n, hn, hqn⟩
      have : a = n := by exact_mod_cast hqa.symm.trans hqn
      exact ha (this ▸ hn)
    rw [hunion]
    refine ⟨hfa_fin.union hfin, ?_⟩
    rw [Set.ncard_union_eq hdisj hfa_fin hfin, Finset.sum_insert ha]
    push_cast
    rw [hfa, hcard]

private theorem cutoff_eq (N : ℕ) : 𝐒 N =
    Set.ofPred fun q : Quaternion ℚ =>
      q ∈ 𝐇 ∧ ∃ n ∈ Finset.Ioc 0 N, Quaternion.normSq q = (n : ℚ) := by
  ext q
  simp only [Set.mem_ofPred, Finset.mem_Ioc]
  constructor
  · rintro ⟨hq, hq0, hqN⟩
    obtain ⟨n, hn⟩ := hurwitz_normSq_nat hq
    refine ⟨hq, n, ⟨?_, ?_⟩, hn⟩
    · rcases Nat.eq_zero_or_pos n with h | h
      · exact absurd (Quaternion.normSq_eq_zero.mp (by rw [hn, h, Nat.cast_zero])) hq0
      · exact h
    · rw [hn] at hqN
      exact_mod_cast hqN
  · rintro ⟨hq, n, ⟨hn0, hnN⟩, hn⟩
    refine ⟨hq, fun h0 => ?_, ?_⟩
    · rw [h0, _root_.map_zero] at hn
      have : n = 0 := by exact_mod_cast hn.symm
      omega
    · rw [hn]
      exact_mod_cast hnN

private theorem squarefree_mem (Gq : Set (Quaternion ℚ)) (hGq : IsQuaternionGreedy Gq)
    (q : Quaternion ℚ) (hq : q ∈ 𝐇) (n : ℕ) (hn : Squarefree n)
    (hqn : Quaternion.normSq q = (n : ℚ)) : q ∈ Gq := by
  refine (hGq q).2 ⟨hq, ?_, ?_⟩
  · apply Quaternion.normSq_ne_zero.mp
    rw [hqn]
    exact_mod_cast hn.ne_zero
  · rintro ⟨a, ha, r, hr, _, hr1, _, heq⟩
    obtain ⟨m, k, -, hk, hnk⟩ := hurwitz_normSq_eq_mul_sq heq hqn ((hGq a).1 ha).1 hr
    have hdvd : k * k ∣ n := ⟨m, by simpa [pow_two, mul_comm] using hnk⟩
    have hk1 : k = 1 := Nat.isUnit_iff.mp (hn k hdvd)
    exact hr1 (by simpa [hk1] using hk)

private theorem density_lower_bound (Gq : Set (Quaternion ℚ)) (hGq : IsQuaternionGreedy Gq)
    (N : ℕ) : (∑ n ∈ Finset.Ioc 0 N, sqfSigma n) / (∑ n ∈ Finset.Ioc 0 N, oddSigma n) ≤
      ρ Gq N := by
  have hpos : ∀ n ∈ Finset.Ioc 0 N, 0 < n := fun n hn => (Finset.mem_Ioc.mp hn).1
  obtain ⟨hfin, hcard⟩ := card_union (Finset.Ioc 0 N) hpos
  obtain ⟨-, hcard'⟩ := card_union ((Finset.Ioc 0 N).filter Squarefree)
    fun n hn => hpos n (Finset.mem_filter.mp hn).1
  rw [← cutoff_eq] at hfin hcard
  have hsub : (Set.ofPred fun q : Quaternion ℚ =>
      q ∈ 𝐇 ∧ ∃ n ∈ (Finset.Ioc 0 N).filter Squarefree, Quaternion.normSq q = (n : ℚ)) ⊆
      Gq ∩ 𝐒 N := by
    rintro q ⟨hq, n, hn, hqn⟩
    obtain ⟨hnI, hns⟩ := Finset.mem_filter.mp hn
    refine ⟨squarefree_mem Gq hGq q hq n hns hqn, ?_⟩
    rw [cutoff_eq]
    exact ⟨hq, n, hnI, hqn⟩
  have hle := Set.ncard_le_ncard hsub (hfin.subset Set.inter_subset_right)
  have hle' : ∑ n ∈ (Finset.Ioc 0 N).filter Squarefree, 24 * oddSigma n ≤
      ((Gq ∩ 𝐒 N).ncard : ℝ) := by
    rw [← hcard']
    exact_mod_cast hle
  have hA : ∑ n ∈ (Finset.Ioc 0 N).filter Squarefree, 24 * oddSigma n =
      24 * ∑ n ∈ Finset.Ioc 0 N, sqfSigma n := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [sqfSigma, pmul_apply, sqfInd_apply]
    split_ifs <;> ring
  have hcard2 : ((𝐒 N).ncard : ℝ) = 24 * ∑ n ∈ Finset.Ioc 0 N, oddSigma n := by
    rw [hcard, Finset.mul_sum]
  have hB : 0 ≤ 24 * ∑ n ∈ Finset.Ioc 0 N, oddSigma n := hcard2 ▸ Nat.cast_nonneg _
  rw [hcard2, ← mul_div_mul_left (∑ n ∈ Finset.Ioc 0 N, sqfSigma n) _
    (by norm_num : (24 : ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (by rw [← hA]; exact hle') hB

private theorem zeta_three_eq :
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 = ∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹ := by
  rw [summable_invCube.tsum_eq_zero_add]
  simp

private theorem zeta_three_pos : 0 < ∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹ :=
  summable_invCube.tsum_pos (fun n => by positivity) 1 (by norm_num)

end Helpers

open Filter Topology

/-- **Squarefree norms and the lower density of the quaternion greedy set.** A Hurwitz quaternion is
a quaternion whose four rational coordinates are either all integers or all halves of odd integers;
the norm $\mathrm{Nm}(q)$ of a quaternion $q$ is the sum of the squares of its coordinates. For a
natural number $N$ let $S(N)$ be the set of nonzero Hurwitz quaternions of norm at most $N$. Let
$\mathcal{G}$ be a set of quaternions such that a quaternion $q$ lies in $\mathcal{G}$ if and only
if $q$ is a nonzero Hurwitz quaternion and there are no $a \in \mathcal{G}$ and Hurwitz quaternion
$r \ne 0$ with norm $\mathrm{Nm}(r) \ne 1$, $ar \in \mathcal{G}$ and $q = ar^2$ (this recursion on
the norm characterizes the quaternion greedy set). Then $\mathcal{G}$ contains every Hurwitz
quaternion whose norm is a squarefree natural number, and
$$\liminf_{N \to \infty} \frac{|\mathcal{G} \cap S(N)|}{|S(N)|} \ge \frac{60}{7 \pi^2 \zeta(3)},$$
where $\zeta(3) = \sum_{n \ge 1} n^{-3}$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Proposition 17. -/
public theorem quaternionGreedy_squarefree_norm_and_lowerDensity
    (Gq : Set (Quaternion ℚ)) (hGq : IsQuaternionGreedy Gq) :
    (∀ q ∈ 𝐇, (∃ n : ℕ, Squarefree n ∧ Quaternion.normSq q = (n : ℚ)) → q ∈ Gq) ∧
      60 / (7 * Real.pi ^ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) ≤
        Filter.liminf (fun N : ℕ => ρ Gq N) Filter.atTop
    := by
  refine ⟨fun q hq ⟨n, hn, hqn⟩ => squarefree_mem Gq hGq q hq n hn hqn, ?_⟩
  rw [zeta_three_eq]
  set Z := ∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹ with hZ
  have hZpos : 0 < Z := zeta_three_pos
  have hcorr : ∑' n : ℕ, corr n / (n : ℝ) ^ 2 = 5 / 7 / Z := by
    rw [eq_div_iff hZpos.ne', ← corrSq_tsum_mul_zeta3]
    simp only [corrSq_apply]
    rw [hZ]
  have hratio := (tendsto_sqfSigma_sum.div tendsto_oddSigma_sum (by positivity))
  rw [hcorr] at hratio
  have hC : 1 / 2 * (5 / 7 / Z) / (1 / 4 * (Real.pi ^ 2 / 6)) =
      60 / (7 * Real.pi ^ 2 * Z) := by
    field_simp
    ring
  rw [hC] at hratio
  have hr : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Ioc 0 N, sqfSigma n) /
      (∑ n ∈ Finset.Ioc 0 N, oddSigma n)) atTop (𝓝 (60 / (7 * Real.pi ^ 2 * Z))) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ^ 2 ≠ 0 := by positivity
    rw [Pi.div_apply, div_div_div_cancel_right₀ hN0]
  have hbdd : ∀ N : ℕ, ρ Gq N ≤ 1 := by
    intro N
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    have hfin := (card_union (Finset.Ioc 0 N) fun n hn => (Finset.mem_Ioc.mp hn).1).1
    rw [← cutoff_eq] at hfin
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right hfin
  calc 60 / (7 * Real.pi ^ 2 * Z)
      = Filter.liminf (fun N : ℕ => (∑ n ∈ Finset.Ioc 0 N, sqfSigma n) /
          (∑ n ∈ Finset.Ioc 0 N, oddSigma n)) Filter.atTop := hr.liminf_eq.symm
    _ ≤ Filter.liminf (fun N : ℕ => ρ Gq N) Filter.atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall (density_lower_bound Gq hGq))
          hr.isBoundedUnder_ge (Filter.isCoboundedUnder_ge_of_le atTop hbdd)

end

end MetaMathlibExt

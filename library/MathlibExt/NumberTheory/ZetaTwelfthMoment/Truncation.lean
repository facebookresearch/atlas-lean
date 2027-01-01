/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.AbelTail
public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Alternating
public import MathlibExt.NumberTheory.ZetaTwelfthMoment.WindowBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximation by smooth alternating polynomials

The real weight can be varied without changing the estimate on the unweighted oscillation.
We retain the alternating-series multiplier on the zeta function, so no lower bound on
that multiplier is needed in the approximation.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Complex Filter
open scoped ComplexConjugate Topology

/-- The smooth alternating polynomial with real weight `n^(-σ)` and phase `exp(i t log n)`.
The cutoff is one up to `32 T` and vanishes from `64 T` onwards for positive `T`. -/
@[expose] public def polynomialAt (σ T t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊64 * T⌋₊, (-1 : ℂ) ^ n * ↑(cutoff (n / (32 * T)) * (n : ℝ) ^ (-σ)) *
    cexp (↑(t * Real.log n) * I)

/-- At exponent `1/2`, `polynomialAt` equals the critical-line polynomial for all
real `T, t`. -/
public lemma polynomialAt_half (T t : ℝ) : polynomialAt (1 / 2) T t = polynomial T t := by
  rw [polynomial_eq, polynomialAt]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [term, coeff, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n),
    div_eq_mul_inv (cutoff _)]

private lemma power_term {n : ℕ} (hn : 0 < n) (σ t : ℝ) :
    (-1 : ℂ) ^ n / (n : ℂ) ^ ((σ : ℂ) + t * I) = (n : ℝ) ^ (-σ) • oscillation t n := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [oscillation, real_smul, Complex.ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast,
    ofReal_neg, Complex.cpow_neg, Complex.cpow_add _ _ hn',
    Complex.cpow_def_of_ne_zero hn' ((t : ℂ) * I), ← Complex.natCast_log,
    Complex.exp_neg, ofReal_mul, show (↑(Real.log n) : ℂ) * (t * I) = t * ↑(Real.log n) * I by ring,
    div_eq_mul_inv, mul_inv_rev]
  ring

private lemma conj_poly (σ T t : ℝ) (hT : 1 ≤ T) {N : ℕ} (hN : ⌊64 * T⌋₊ ≤ N) :
    conj (polynomialAt σ T t) = ∑ n ∈ Icc 1 N,
      (cutoff (n / (32 * T)) * (n : ℝ) ^ (-σ)) • oscillation t n := by
  have ht := zero_lt_one.trans_le hT
  rw [polynomialAt, map_sum]
  refine Eq.trans ?_ (sum_subset (Icc_subset_Icc le_rfl hN) ?_)
  · refine sum_congr rfl fun n _ ↦ ?_
    simp only [oscillation, real_smul, map_mul, map_pow, map_neg, map_one, conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I, mul_neg]
    ring
  · intro n hn hn'
    have hl : ⌊64 * T⌋₊ < n := lt_of_not_ge fun h ↦ hn' (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, h⟩)
    have hz : cutoff (n / (32 * T)) = 0 := by
      apply cutoff_zero
      rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      linarith [Nat.lt_of_floor_lt hl]
    rw [hz, zero_mul, zero_smul]

private lemma error_sum (σ T t : ℝ) (hT : 1 ≤ T) {N : ℕ} (hN : ⌊64 * T⌋₊ ≤ N) :
    let m := ⌊32 * T⌋₊ + 1
    (∑ n ∈ Icc 1 N, (-1 : ℂ) ^ n / (n : ℂ) ^ ((σ : ℂ) + t * I)) - conj (polynomialAt σ T t) =
      ∑ j ∈ range (N + 1 - m), ((1 - cutoff (((m + j : ℕ) : ℝ) / (32 * T))) *
        ((m + j : ℕ) : ℝ) ^ (-σ)) • oscillation t (m + j) := by
  intro m
  let f := fun n : ℕ ↦ ((1 - cutoff (n / (32 * T))) * (n : ℝ) ^ (-σ)) • oscillation t n
  rw [conj_poly σ T t hT hN, ← sum_sub_distrib, ← sum_Ico_eq_sum_range f m (N + 1)]
  refine Eq.trans (b := ∑ n ∈ Icc 1 N, f n) (sum_congr rfl ?_) ?_
  · intro n hn
    rw [power_term (mem_Icc.mp hn).1]
    unfold f
    rw [sub_mul, one_mul, sub_smul]
  · symm
    apply sum_subset
    · intro n hn
      rw [mem_Ico] at hn
      rw [mem_Icc]
      unfold m at hn
      omega
    · intro n hn hn'
      have hle : n ≤ ⌊32 * T⌋₊ := Nat.le_of_not_gt fun h ↦
        hn' (mem_Ico.mpr ⟨h, Nat.lt_succ_of_le (mem_Icc.mp hn).2⟩)
      have ht := zero_lt_one.trans_le hT
      have hc : cutoff (n / (32 * T)) = 1 := by
        apply cutoff_one
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
        exact (Nat.le_floor_iff (by positivity)).mp hle
      simp [f, hc]

/-- **Uniform smooth truncation in the first quadrant.** There exists an absolute `K > 0`
such that for every `σ > 0`, `T ≥ 1`, `T/2 ≤ t ≤ 3T` and `s = σ + it`, the difference between
`(2^(1-s) - 1) ζ(s)` and the conjugate of `polynomialAt σ T t` has norm at most `K T^(-σ)`. -/
public theorem smooth_truncation :
    ∃ K : ℝ, 0 < K ∧ ∀ σ T t : ℝ, 0 < σ → 1 ≤ T → T / 2 ≤ t → t ≤ 3 * T →
      let s := (σ : ℂ) + t * I
      ‖((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s - conj (polynomialAt σ T t)‖ ≤ K * T ^ (-σ) := by
  obtain ⟨K, hK, h⟩ := alternating_tail
  refine ⟨K, hK, ?_⟩
  intro σ T t hσ hT ha hb s
  have ht : 0 < t := by linarith
  have hs := tendsto_alternating (s := s) (by simpa [s] using hσ) (by simpa [s] using ht)
  apply le_of_tendsto (hs.sub_const (conj (polynomialAt σ T t))).norm
  filter_upwards [eventually_ge_atTop ⌊64 * T⌋₊] with N hN
  unfold s
  rw [error_sum σ T t hT hN]
  have hm : 32 * T < ((⌊32 * T⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  exact h σ T t _ _ hσ hT ht.le (by linarith) (by linarith)

end MetaMathlibExt.ZetaTwelfthMoment

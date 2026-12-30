/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.WindowBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The diagonal and the positive differences in the packet energy

The Gram matrix of the translates has entries given by the compact window. Its
Hermitian symmetry reduces the sum to the diagonal and twice the real part of the
contribution from positive differences.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Complex MeasureTheory Finset
open scoped Real SchwartzMap ComplexConjugate

/-- Entry in the energy expansion indexed by the two positive integers `m` and `n`. -/
@[expose] public def pair (T G t : ℝ) (m n : ℕ) : ℂ :=
  term T t m * conj (term T t n) * window (G * Real.log m / (2 * π) - G * Real.log n / (2 * π))

private lemma expand (T G t : ℝ) :
    (energy T G t : ℂ) = ∑ m ∈ Icc 1 ⌊64 * T⌋₊, ∑ n ∈ Icc 1 ⌊64 * T⌋₊, pair T G t m n := by
  let F (n : ℕ) : 𝓢(ℝ, ℂ) := term T t n • windowAt (G * Real.log n / (2 * π))
  have h (m n : ℕ) : Integrable (fun x : ℝ ↦ F m x * conj (F n x)) := by
    apply (F m).integrable.mul_bdd (c := ‖(F n).toBoundedContinuousFunction‖)
    · exact (Complex.continuous_conj.comp (F n).continuous).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x ↦ by
        rw [Complex.norm_conj]
        exact (F n).toBoundedContinuousFunction.norm_coe_le_norm x
  let S := Icc 1 ⌊64 * T⌋₊
  change (↑(∫ x : ℝ, ‖(∑ n ∈ S, F n) x‖ ^ 2) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp only [← normSq_eq_norm_sq, ← Complex.mul_conj, _root_.sum_apply, map_sum, sum_mul_sum]
  rw [integral_finsetSum _ (fun m _ ↦ integrable_finsetSum _ (fun n _ ↦ h m n))]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ (fun n _ ↦ h m n)]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [pair, window_eq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [F, _root_.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma pair_swap (T G t : ℝ) (m n : ℕ) :
    (pair T G t m n).re = (pair T G t n m).re := by
  have he : pair T G t m n = conj (pair T G t n m) := by
    rw [pair, pair, window_eq, window_eq, map_mul, map_mul, starRingEnd_self_apply,
      ← integral_conj]
    rw [mul_comm (conj (term T t n))]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by simp [mul_comm]
  rw [he, Complex.conj_re]

private lemma term_norm (T t : ℝ) (m : ℕ) :
    ‖term T t m‖ = cutoff (m / (32 * T)) / Real.sqrt m := by
  rw [term, norm_mul, norm_exp_ofReal_mul_I, mul_one, coeff, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg cutoff.nonneg (Real.sqrt_nonneg _))]

/-- For `T > 0` and any `t`, the term at index `n > ⌊64 T⌋` vanishes. -/
public lemma term_zero {T : ℝ} (hT : 0 < T) (t : ℝ) {n : ℕ} (hn : ⌊64 * T⌋₊ < n) :
    term T t n = 0 := by
  have hc : cutoff (n / (32 * T)) = 0 := by
    apply cutoff_zero
    rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    linarith [Nat.lt_of_floor_lt hn]
  simp [term, coeff, hc]

private lemma diagonal (T G t : ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (pair T G t n n).re ≤ ‖window 0‖ * (1 + Real.log N) := by
  have hh : ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log N := by
    simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun n hn ↦ (Complex.re_le_norm _).trans ?_
  rw [pair, sub_self, norm_mul, norm_mul, Complex.norm_conj, term_norm, ← sq, div_pow,
    Real.sq_sqrt (by positivity), mul_comm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ cutoff.nonneg cutoff.le_one)) (norm_nonneg _)

private lemma differences (N : ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ m n, f m n = f n m) (hz : ∀ m n, N < m → f m n = 0) :
    ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, f m n =
      ∑ n ∈ Icc 1 N, f n n + 2 * ∑ h ∈ Icc 1 N, ∑ n ∈ Icc 1 N, f (n + h) n := by
  let S := Icc 1 N
  let g := fun m n ↦ if n < m then f m n else 0
  have split (m n : ℕ) : f m n = (if m = n then f m n else 0) + (g m n + g n m) := by
    rcases lt_trichotomy m n with h | rfl | h
    · simp [g, h, h.not_gt, h.ne, hs m n]
    · simp [g]
    · simp [g, h, h.not_gt, h.ne']
  have row (n) (hn : n ∈ S) : ∑ m ∈ S, g m n = ∑ h ∈ S, f (n + h) n := by
    have h₁ : 1 ≤ n := (mem_Icc.mp hn).1
    have h₂ : n ≤ N := (mem_Icc.mp hn).2
    have hfull : ∑ h ∈ S with n + h ≤ N, f (n + h) n = ∑ h ∈ S, f (n + h) n := by
      refine sum_subset (filter_subset _ _) ?_
      intro h hh hn'
      exact hz _ _ (lt_of_not_ge fun he ↦ hn' (mem_filter.mpr ⟨hh, he⟩))
    unfold g
    rw [← sum_filter, ← hfull]
    refine sum_bij' (fun m _ ↦ m - n) (fun h _ ↦ n + h) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [S, mem_filter, mem_Icc] at hi
    all_goals
      first | omega | rw [Nat.add_sub_of_le (by omega)] | simp only [S, mem_filter, mem_Icc]; omega
  have hg : ∑ m ∈ S, ∑ n ∈ S, g m n = ∑ h ∈ S, ∑ n ∈ S, f (n + h) n := by
    rw [sum_comm, sum_congr rfl row, sum_comm]
  calc
    _ = ∑ m ∈ S, ∑ n ∈ S, ((if m = n then f m n else 0) + (g m n + g n m)) :=
      sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ split m n
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq]
      rw [show (∑ m ∈ S, if m ∈ S then f m m else 0) = ∑ m ∈ S, f m m from
        sum_congr rfl fun m hm ↦ ite_eq_left hm, sum_comm (f := fun m n ↦ g n m), hg, two_mul]

/-- For `T > 0`, the packet energy is bounded by its harmonic diagonal estimate plus twice
the real part of the positive-difference terms, with both indices from one to `⌊64 T⌋`. -/
public lemma energy_le_pairs {T : ℝ} (hT : 0 < T) (G t : ℝ) :
    energy T G t ≤ ‖window 0‖ * (1 + Real.log ⌊64 * T⌋₊) +
      2 * (∑ h ∈ Icc 1 ⌊64 * T⌋₊, ∑ n ∈ Icc 1 ⌊64 * T⌋₊, pair T G t (n + h) n).re := by
  have he := congrArg Complex.re (expand T G t)
  simp only [Complex.ofReal_re, Complex.re_sum] at he ⊢
  rw [he, differences _ _ (pair_swap T G t) (fun m n hm ↦ by simp [pair, term_zero hT t hm])]
  exact add_le_add_left (diagonal T G t _) _

end MetaMathlibExt.ZetaTwelfthMoment

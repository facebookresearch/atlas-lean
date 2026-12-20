/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedFibonacciZetaLGeneralizedFibonacciZetaMeromorphicContinuation
import Mathlib.Data.Int.Fib.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for meromorphic continuation of the Fibonacci zeta function
-/

open MetaMathlibExt

-- Integer Fibonacci realizes the order-two recurrence.
private theorem fib_is_order_two : IsLGeneralizedFibonacci 2 Int.fib := by
  refine ⟨fun n hlo hhi => ?_, Int.fib_one, fun n _ => ?_⟩
  · have : n = 0 := by omega
    simp [this]
  · have h := Int.fib_add_two (n - 2)
    simp [Finset.sum_range_succ]
    convert h using 1 <;> ring_nf

open Filter
open scoped Topology

-- The roots other than the golden ratio have norm less than one.
private theorem otherRoots_two_norm_lt_one :
    ∀ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio, ‖β‖ < 1 := by
  intro β hmem
  have hm := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hmem)
  have hne : β ≠ (Real.goldenRatio : ℂ) := Finset.ne_of_mem_erase hmem
  have heval := Polynomial.isRoot_of_mem_roots hm
  rw [lGeneralizedFibonacciCharacteristic_two, Polynomial.IsRoot.def] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at heval
  have hg : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  have hz : (β - Real.goldenRatio) * (β + Real.goldenRatio - 1) = 0 := by
    linear_combination heval - (hg : _ = _)
  have hval : β = (1 : ℂ) - Real.goldenRatio := by
    have hh := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hh
  rw [hval, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith [Real.one_lt_goldenRatio])]
  linarith [Real.goldenRatio_lt_two]

example :
    ∃ f : ℂ → ℂ,
      f (1 + Complex.I) = ∑' j : ℕ, (Int.fib ((j : ℤ) + 1) : ℂ) ^ (-(1 + Complex.I)) ∧
      (∀ t : ℝ, 0 < t → DifferentiableAt ℂ f ((t : ℂ) + Complex.I)) ∧
      ∃ r : ℂ,
        let p := lGeneralizedFibonacciZetaCorollaryPole 2 1 Real.goldenRatio 0
        Tendsto (fun s : ℂ => (s - p) * f s) (𝓝[≠] p) (𝓝 r) := by
  obtain ⟨f, hseries, hdiff, hlimit⟩ :=
    lGeneralizedFibonacciZeta_meromorphicContinuation 2 le_rfl Int.fib fib_is_order_two
      Real.goldenRatio Real.one_lt_goldenRatio
      (by simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm])
  refine ⟨f, hseries _ (by norm_num), ?_, ?_⟩
  · intro t ht
    apply hdiff
    change ¬ ∃ (κ : ℂ → ℕ) (n : ℤ),
      (t : ℂ) + Complex.I = lGeneralizedFibonacciZetaPole 2 Real.goldenRatio κ n
    rintro ⟨κ, n, he⟩
    have hβ := otherRoots_two_norm_lt_one
    have hlog : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
    have hnonneg : 0 ≤ Real.goldenRatio := by linarith [Real.one_lt_goldenRatio]
    have hsumRe :
        (∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio,
          (κ β : ℂ) * Complex.log β).re =
        ∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio, (κ β : ℝ) * Real.log ‖β‖ := by
      change Complex.reAddGroupHom _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro β _
      simp [Complex.mul_re, Complex.log_re]
    have hiRe : (2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_im]
    have hσ := congrArg Complex.re he
    rw [lGeneralizedFibonacciZetaPole, ← Complex.ofReal_log hnonneg] at hσ
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.neg_re,
      Complex.natCast_re, Complex.div_ofReal_re, hiRe, hsumRe, zero_add] at hσ
    have hsum : (∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio,
        (κ β : ℝ) * Real.log ‖β‖) ≤ 0 :=
      Finset.sum_nonpos fun β hb => mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (norm_nonneg _) (hβ β hb).le)
    linarith [div_nonpos_of_nonpos_of_nonneg hsum hlog.le,
      Nat.cast_nonneg (α := ℝ) (∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio, κ β)]
  · exact hlimit _ (lGeneralizedFibonacciZeta_corollaryPole_mem 2 le_rfl Real.goldenRatio
      Real.one_lt_goldenRatio (by simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm])
      1 (by norm_num) 0)

-- The residue of the Fibonacci zeta function at its pole `0` is `1 / log φ`.
example : ∃ f : ℂ → ℂ,
    (∀ s : ℂ, 0 < s.re → f s = ∑' j : ℕ, (Int.fib ((j : ℤ) + 1) : ℂ) ^ (-s)) ∧
      Tendsto (fun s : ℂ => s * f s) (𝓝[≠] 0) (𝓝 (1 / Complex.log Real.goldenRatio)) := by
  have hroot : Real.goldenRatio ^ 2 = ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
    simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm]
  obtain ⟨f, hseries, hdiff, -⟩ :=
    lGeneralizedFibonacciZeta_meromorphicContinuation 2 le_rfl Int.fib fib_is_order_two
      Real.goldenRatio Real.one_lt_goldenRatio hroot
  refine ⟨f, hseries, ?_⟩
  have hlog : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hnonneg : 0 ≤ Real.goldenRatio := by linarith [Real.one_lt_goldenRatio]
  have hL : Complex.log (Real.goldenRatio : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log hnonneg]
    exact Complex.ofReal_ne_zero.mpr hlog.ne'
  -- `0` is the pole only of the index `(0, 0)`
  have hunique : ∀ (κ' : ℂ → ℕ) (n' : ℤ),
      lGeneralizedFibonacciZetaPole 2 Real.goldenRatio κ' n' =
          lGeneralizedFibonacciZetaPole 2 Real.goldenRatio (fun _ => 0) 0 →
        n' = 0 ∧ ∀ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio,
          κ' β = (fun _ => 0) β := by
    intro κ' n' he
    rw [lGeneralizedFibonacciZetaPole_zero] at he
    have hsumRe :
        (∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio,
          (κ' β : ℂ) * Complex.log β).re =
        ∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio, (κ' β : ℝ) * Real.log ‖β‖ := by
      change Complex.reAddGroupHom _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro β _
      simp [Complex.mul_re, Complex.log_re]
    have hiRe : (2 * (n' : ℂ) * (Real.pi : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_im]
    have hσ := congrArg Complex.re he
    rw [lGeneralizedFibonacciZetaPole, ← Complex.ofReal_log hnonneg] at hσ
    simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.div_ofReal_re, hiRe,
      hsumRe, zero_add, Complex.zero_re] at hσ
    have hsum : (∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio,
        (κ' β : ℝ) * Real.log ‖β‖) ≤ 0 :=
      Finset.sum_nonpos fun β hb => mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (norm_nonneg _) (otherRoots_two_norm_lt_one β hb).le)
    have hK : ((∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio, κ' β : ℕ) : ℝ) = 0 := by
      have := div_nonpos_of_nonpos_of_nonneg hsum hlog.le
      have := Nat.cast_nonneg (α := ℝ)
        (∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio, κ' β)
      linarith
    have hK' : ∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio, κ' β = 0 := by
      exact_mod_cast hK
    have hκ := Finset.sum_eq_zero_iff.mp hK'
    refine ⟨?_, hκ⟩
    have hsum0 : ∑ β ∈ lGeneralizedFibonacciOtherRoots 2 Real.goldenRatio,
        (κ' β : ℂ) * Complex.log β = 0 :=
      Finset.sum_eq_zero fun β hβ => by simp [hκ β hβ]
    rw [lGeneralizedFibonacciZetaPole, hK', hsum0, Nat.cast_zero, neg_zero, zero_add, add_zero,
      div_eq_zero_iff] at he
    rcases he with he | he
    · simpa [Real.pi_ne_zero, Complex.I_ne_zero] using he
    · exact absurd he hL
  have h := lGeneralizedFibonacciZeta_residue 2 le_rfl Int.fib fib_is_order_two
    Real.goldenRatio Real.one_lt_goldenRatio hroot (fun _ => 0) 0 hunique f hseries hdiff
  simpa [lGeneralizedFibonacciZetaResidue, lGeneralizedFibonacciZetaPole_zero] using h

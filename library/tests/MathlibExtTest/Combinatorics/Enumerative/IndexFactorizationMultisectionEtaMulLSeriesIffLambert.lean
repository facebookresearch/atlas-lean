/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionEtaMulLSeriesIffLambert
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Tests for Borwein's eta–Lambert correspondence

On the Kronecker-delta sequence the correspondence is the geometric-series identity
`x / (1 + x) = ∑' n, (-1)^n x^(n+1)`: each direction below proves one side
directly and derives the other from
`MetaMathlibExt.eta_mul_LSeries_iff_lambert`. A second instance with the constant
sequence `a n = 1` exercises the divisor regrouping through the Dirichlet
convolution `b = LSeries.convolution etaSeq a`.
-/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.IndexFactorizationMultisectionEtaMulLSeriesIffLambert

/-- The Kronecker delta at `1`, as a sequence vanishing at `0`. -/
private noncomputable def deltaOne : ℕ → ℂ := fun n => if n = 1 then 1 else 0

/-- The alternating-sign coefficients of the Dirichlet eta function. -/
private noncomputable def etaSeq : ℕ → ℂ := fun n => (-1:ℂ)^(n+1)

/-- The delta sequence is bounded by `1 * n ^ (0:ℝ)`. -/
private theorem deltaOne_bound :
    ∀ n : ℕ, 1 ≤ n → ‖deltaOne n‖ ≤ (1:ℝ) * (n:ℝ)^(0:ℝ) := by
  intro n _
  by_cases hn : n = 1
  · subst hn
    simp [deltaOne]
  · have hd0 : deltaOne n = 0 := ite_eq_right hn
    rw [hd0, norm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The eta coefficients are bounded by `1 * n ^ (0:ℝ)`. -/
private theorem etaSeq_bound : ∀ n : ℕ, 1 ≤ n → ‖etaSeq n‖ ≤ (1:ℝ) * (n:ℝ)^(0:ℝ) := by
  intro n _
  have h1 : ‖etaSeq n‖ = 1 := by simp [etaSeq]
  rw [h1]
  simp

/-- On the delta sequence the Lambert side collapses to `x / (1 + x)`. -/
private theorem deltaOne_lambert (x : ℝ) :
    (∑' n : ℕ, deltaOne (n+1) * (x:ℂ)^(n+1) / (1 + (x:ℂ)^(n+1)))
      = (x:ℂ) / (1 + (x:ℂ)) := by
  have h1 : ∀ b : ℕ, b ≠ 0 →
      deltaOne (b+1) * (x:ℂ)^(b+1) / (1 + (x:ℂ)^(b+1)) = 0 := by
    intro b hb
    have hne : b + 1 ≠ 1 := by omega
    have hd0 : deltaOne (b+1) = 0 := ite_eq_right hne
    rw [hd0, zero_mul, zero_div]
  have hsum : (∑' n : ℕ, deltaOne (n+1) * (x:ℂ)^(n+1) / (1 + (x:ℂ)^(n+1)))
      = deltaOne (0+1) * (x:ℂ)^(0+1) / (1 + (x:ℂ)^(0+1)) :=
    (hasSum_single (0:ℕ) (fun b hb => h1 b hb)).tsum_eq
  rw [hsum]
  have e1 : (0:ℕ) + 1 = 1 := by omega
  rw [e1]
  simp [deltaOne]

/-- The eta Lambert series is the geometric series `x / (1 + x)`. -/
private theorem etaSeq_lambert (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' n : ℕ, etaSeq (n+1) * (x:ℂ)^(n+1)) = (x:ℂ) / (1 + (x:ℂ)) := by
  have hterm : ∀ n : ℕ, etaSeq (n+1) * (x:ℂ)^(n+1) = (x:ℂ) * (-(x:ℂ))^n := fun n => by
    have h2 : (-1:ℂ)^(2:ℕ) = 1 := by norm_num
    have e1 : (-1:ℂ)^(n+1+1) = (-1:ℂ)^n := by
      have hexp : n+1+1 = n+2 := by omega
      rw [hexp, pow_add, h2, mul_one]
    simp only [etaSeq]
    rw [e1, neg_pow (x:ℂ) n]
    ring
  have hnorm : ‖-((x:ℂ))‖ < 1 := by
    rw [norm_neg, Complex.norm_of_nonneg hx0.le]
    exact hx1
  have hgeom : HasSum (fun n : ℕ => (-(x:ℂ))^n) (1 - (-(x:ℂ)))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have hmul := HasSum.mul_left (x:ℂ) hgeom
  calc (∑' n : ℕ, etaSeq (n+1) * (x:ℂ)^(n+1))
      = ∑' n : ℕ, (x:ℂ) * (-(x:ℂ))^n := tsum_congr hterm
    _ = (x:ℂ) * (1 - (-(x:ℂ)))⁻¹ := hmul.tsum_eq
    _ = (x:ℂ) / (1 + (x:ℂ)) := by rw [sub_neg_eq_add, div_eq_mul_inv]

/-- The L-series of the delta sequence is `1`. -/
private theorem deltaOne_lseries (s : ℂ) : LSeries deltaOne s = 1 := by
  have h1 : ∀ b : ℕ, b ≠ 1 → LSeries.term deltaOne s b = 0 := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      exact LSeries.term_zero _ _
    · rw [LSeries.term_of_ne_zero hb0]
      have hd0 : deltaOne b = 0 := ite_eq_right hb
      rw [hd0, zero_div]
  have hsum : (∑' n : ℕ, LSeries.term deltaOne s n) = LSeries.term deltaOne s 1 :=
    (hasSum_single (1:ℕ) (fun b hb => h1 b hb)).tsum_eq
  have hterm : LSeries.term deltaOne s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    have hd1 : deltaOne 1 = 1 := ite_eq_left rfl
    simp [hd1]
  simp only [LSeries]
  rw [hsum, hterm]

-- The L-series identity for the delta sequence, via the correspondence:
-- the Lambert side is `x / (1 + x)` on both sides.
example : ∀ s : ℝ, max ((0:ℝ) + 2) 1 < s →
    LSeries etaSeq s * LSeries deltaOne s = LSeries etaSeq s := by
  have hmain :=
    (eta_mul_LSeries_iff_lambert deltaOne etaSeq 1 0 deltaOne_bound etaSeq_bound).mpr
  apply hmain
  intro x hx0 hx1
  exact (deltaOne_lambert x).trans (etaSeq_lambert x hx0 hx1).symm

-- The Lambert identity for the delta sequence, via the correspondence:
-- the L-series side holds since the delta L-series is `1`.
example : ∀ x : ℝ, 0 < x → x < 1 →
    (∑' n : ℕ, deltaOne (n+1) * (x:ℂ)^(n+1) / (1 + (x:ℂ)^(n+1)))
      = ∑' n : ℕ, etaSeq (n+1) * (x:ℂ)^(n+1) := by
  have hmain :=
    (eta_mul_LSeries_iff_lambert deltaOne etaSeq 1 0 deltaOne_bound etaSeq_bound).mp
  apply hmain
  intro s hs
  change LSeries (fun n : ℕ => (-1:ℂ)^(n+1)) (s:ℂ) * LSeries deltaOne (s:ℂ)
    = LSeries (fun n : ℕ => (-1:ℂ)^(n+1)) (s:ℂ)
  rw [deltaOne_lseries, mul_one]

/-- The constant-one sequence, which is not the Dirichlet-convolution identity, so
the convolution `bOne` is a nontrivial divisor sum. -/
private noncomputable def oneSeq : ℕ → ℂ := fun _ => 1

/-- The Dirichlet convolution of the eta coefficients with `oneSeq`. -/
private noncomputable def bOne : ℕ → ℂ :=
  LSeries.convolution etaSeq oneSeq

/-- The constant-one sequence is bounded by `1 * n ^ (1:ℝ)`. -/
private theorem oneSeq_bound :
    ∀ n : ℕ, 1 ≤ n → ‖oneSeq n‖ ≤ (1:ℝ) * (n:ℝ)^(1:ℝ) := by
  intro n hn
  have h1 : ‖oneSeq n‖ = 1 := by simp [oneSeq]
  rw [h1, Real.rpow_one, one_mul]
  exact Nat.one_le_cast.mpr hn

/-- `bOne` unfolds to a divisor sum of eta coefficients. -/
private theorem bOne_eq_divisor_sum (n : ℕ) :
    bOne n = ∑ d ∈ n.divisors, etaSeq d := by
  have h1 : bOne n = ∑ p ∈ n.divisorsAntidiagonal, etaSeq p.1 * oneSeq p.2 := by
    simp only [bOne, LSeries.convolution_def]
  have h2 : (∑ p ∈ n.divisorsAntidiagonal, etaSeq p.1 * oneSeq p.2)
      = ∑ d ∈ n.divisors, etaSeq d * oneSeq (n / d) :=
    Nat.sum_divisorsAntidiagonal (fun x y => etaSeq x * oneSeq y)
  rw [h1, h2]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [oneSeq]

/-- The convolution `bOne` is bounded by `1 * n ^ (1:ℝ)`, via `‖b n‖ ≤ n`. -/
private theorem bOne_bound :
    ∀ n : ℕ, 1 ≤ n → ‖bOne n‖ ≤ (1:ℝ) * (n:ℝ)^(1:ℝ) := by
  intro n hn
  rw [Real.rpow_one, one_mul]
  calc ‖bOne n‖ = ‖∑ d ∈ n.divisors, etaSeq d‖ := by rw [bOne_eq_divisor_sum]
    _ ≤ ∑ d ∈ n.divisors, ‖etaSeq d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ n.divisors, 1 := by
        refine Finset.sum_le_sum fun d _ => ?_
        have h1 : ‖etaSeq d‖ = 1 := by simp [etaSeq]
        exact h1.le
    _ = ((n.divisors.card : ℕ):ℝ) := by simp
    _ ≤ (n:ℝ) := Nat.cast_le.mpr (Nat.card_divisors_le_self n)

/-- The Dirichlet side for the constant-one instance, by `LSeries_convolution'`. -/
private theorem oneSeq_lseries_mul (s : ℝ) (hs : max ((1:ℝ) + 2) 1 < s) :
    LSeries etaSeq s * LSeries oneSeq s = LSeries bOne s := by
  have hs1 : (1:ℝ) < s := lt_of_le_of_lt (le_max_right _ _) hs
  have hsum_e : LSeriesSummable etaSeq (s:ℂ) := by
    refine LSeriesSummable_of_bounded_of_one_lt_real (m := (1:ℝ)) (fun n _ => ?_) hs1
    have h1 : ‖etaSeq n‖ = 1 := by simp [etaSeq]
    exact h1.le
  have hsum_o : LSeriesSummable oneSeq (s:ℂ) := by
    refine LSeriesSummable_of_bounded_of_one_lt_real (m := (1:ℝ)) (fun n _ => ?_) hs1
    have h1 : ‖oneSeq n‖ = 1 := by simp [oneSeq]
    exact h1.le
  have hconv := LSeries_convolution' hsum_e hsum_o
  exact hconv.symm

-- The Lambert identity for the constant-one instance, via the correspondence:
-- the Dirichlet side holds by convolution.
example : ∀ x : ℝ, 0 < x → x < 1 →
    (∑' n : ℕ, (x:ℂ)^(n+1) / (1 + (x:ℂ)^(n+1)))
      = ∑' n : ℕ, bOne (n+1) * (x:ℂ)^(n+1) := by
  have hmain :=
    (eta_mul_LSeries_iff_lambert oneSeq bOne 1 1 oneSeq_bound bOne_bound).mp
  have hlam := hmain (fun s hs => oneSeq_lseries_mul s hs)
  intro x hx0 hx1
  have h := hlam x hx0 hx1
  calc (∑' n : ℕ, (x:ℂ)^(n+1) / (1 + (x:ℂ)^(n+1)))
      = ∑' n : ℕ, oneSeq (n+1) * (x:ℂ)^(n+1) / (1 + (x:ℂ)^(n+1)) := by
        simp [oneSeq]
    _ = ∑' n : ℕ, bOne (n+1) * (x:ℂ)^(n+1) := h

end MathlibExtTest.Combinatorics.Enumerative.IndexFactorizationMultisectionEtaMulLSeriesIffLambert

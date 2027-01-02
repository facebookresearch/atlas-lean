/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Primary source: C. de Boor, "On calculating with B-splines",
Journal of Approximation Theory 6 (1972), 50-62,
doi:10.1016/0021-9045(72)90080-9, Section 1, recurrence (10).
`B t i k` uses degree `k` where de Boor's `N_{i,k}` uses order `k`
(degree `k-1`), so `B t i k = N_{i,k+1}` with knots `t_j = t j`;
(10) is then the successor case of `B`. The half-open
`t i ≤ x < t (i+1)` span is de Boor's right-continuity rule. A
recursion term whose knot-span denominator is zero, as at repeated
knots, contributes `0` regardless of its numerator, because Lean's
real division gives `a / 0 = 0`. `B_partition_of_unity` sums
`B t i k`, `i < m-k`, over `[t k, t (m-k))` for knots `t 0, …, t m`.
-/

@[expose] public section

namespace MathlibExt.Interpolation.BSpline

/-- B-spline basis by Cox-de Boor: `B t i k` is the degree-`k` basis
function on the knots `t` (de Boor's `N_{i,k+1}`), and degree `0` is the
indicator of `[t i, t (i + 1))`. A recursion term whose knot-span
denominator is zero, as at repeated knots, contributes zero regardless of
its numerator, because Lean's real division gives `a / 0 = 0`. -/
noncomputable def B (t : ℕ → ℝ) (i : ℕ) : ℕ → ℝ → ℝ
  | 0, x => if t i ≤ x ∧ x < t (i + 1) then 1 else 0
  | k + 1, x =>
    (x - t i) / (t (i + k + 1) - t i) * B t i k x +
      (t (i + k + 2) - x) / (t (i + k + 2) - t (i + 1)) * B t (i + 1) k x

/-- L1. Local support: for nondecreasing knots `t`, `B t i k x ≠ 0` forces
`x ∈ [t i, t (i + k + 1))`. -/
theorem B_local_support {t : ℕ → ℝ} {i k : ℕ} {x : ℝ}
    (ht : Monotone t) (h : B t i k x ≠ 0) :
    t i ≤ x ∧ x < t (i + k + 1) := by
  revert h
  revert i
  induction k with
  | zero =>
    intro i h
    simp only [B] at h
    have hc : t i ≤ x ∧ x < t (i + 1) := by
      by_contra hc
      exact h (ite_eq_right hc)
    simpa using hc
  | succ k ih =>
    intro i h
    simp only [B] at h
    have hB : B t i k x ≠ 0 ∨ B t (i + 1) k x ≠ 0 := by
      by_contra hc
      have hz1 : B t i k x = 0 := by
        by_contra hz1
        exact hc (Or.inl hz1)
      have hz2 : B t (i + 1) k x = 0 := by
        by_contra hz2
        exact hc (Or.inr hz2)
      simp only [hz1, hz2, mul_zero, add_zero] at h
      exact h rfl
    cases hB with
    | inl hB =>
      obtain ⟨hlo, hhi⟩ := @ih i hB
      exact ⟨hlo, lt_of_lt_of_le hhi (ht (by omega))⟩
    | inr hB =>
      obtain ⟨hlo, hhi⟩ := @ih (i + 1) hB
      refine ⟨le_trans (ht (by omega)) hlo, ?_⟩
      rwa [show i + 1 + k + 1 = i + (k + 1) + 1 by omega] at hhi

/-- N1. Nonnegativity: for nondecreasing knots `t`, every basis function is
nonnegative. -/
theorem B_nonneg {t : ℕ → ℝ} {i k : ℕ} {x : ℝ}
    (ht : Monotone t) : 0 ≤ B t i k x := by
  revert i
  induction k with
  | zero =>
    intro i
    simp only [B]
    split <;> simp
  | succ k ih =>
    intro i
    simp only [B]
    apply add_nonneg
    · by_cases hB : B t i k x = 0
      · simp [hB]
      · have hpos : 0 < B t i k x := lt_of_le_of_ne (@ih i) (Ne.symm hB)
        have hsupp := B_local_support ht hB
        apply mul_nonneg
        · apply div_nonneg
          · exact sub_nonneg.mpr hsupp.1
          · exact sub_nonneg.mpr (ht (by omega))
        · exact le_of_lt hpos
    · by_cases hB : B t (i + 1) k x = 0
      · simp [hB]
      · have hpos : 0 < B t (i + 1) k x :=
          lt_of_le_of_ne (@ih (i + 1)) (Ne.symm hB)
        have hsupp := B_local_support ht hB
        have hlt : x < t (i + k + 2) := by
          rw [show i + 1 + k + 1 = i + k + 2 by omega] at hsupp
          exact hsupp.2
        apply mul_nonneg
        · apply div_nonneg
          · exact sub_nonneg.mpr (le_of_lt hlt)
          · exact sub_nonneg.mpr (ht (by omega))
        · exact le_of_lt hpos

/-- P1. Partition of unity: for nondecreasing knots `t` and `k < m - k`, the
basis functions `B t i k`, `i < m - k`, sum to `1` on `[t k, t (m - k))`. -/
theorem B_partition_of_unity {t : ℕ → ℝ} {m k : ℕ} {x : ℝ}
    (ht : Monotone t) (hk : k < m - k)
    (hlo : t k ≤ x) (hhi : x < t (m - k)) :
    ∑ i ∈ Finset.range (m - k), B t i k x = 1 := by
  induction k generalizing m x with
  | zero =>
    have hB : ∀ i : ℕ, B t i 0 x =
        (if x < t (i + 1) then (1 : ℝ) else 0) - if x < t i then 1 else 0 := by
      intro i
      by_cases hi : x < t i
      · simp [B, hi, lt_of_lt_of_le hi (ht i.le_succ)]
      · simp [B, hi, not_lt.mp hi]
    rw [Finset.sum_congr rfl fun i _ => hB i,
      Finset.sum_range_sub fun i => if x < t i then (1 : ℝ) else 0,
      ite_eq_left hhi, ite_eq_right (not_lt.mpr hlo), sub_zero]
  | succ k ih =>
    have hIH := ih (m := m) (by omega) (le_trans (ht (by omega)) hlo)
      (lt_of_lt_of_le hhi (ht (by omega)))
    have key : ∀ j : ℕ, (x - t j) / (t (j + k + 1) - t j) * B t j k x
        + (t (j + k + 1) - x) / (t (j + k + 1) - t j) * B t j k x
        = B t j k x := by
      intro j
      by_cases hB : B t j k x = 0
      · simp [hB]
      · obtain ⟨h1, h2⟩ := B_local_support ht hB
        rw [← add_mul, ← add_div, add_comm, sub_add_sub_cancel,
          div_self (sub_ne_zero.mpr (lt_of_le_of_lt h1 h2).ne'), one_mul]
    have hBtop : B t (m - (k + 1)) k x = 0 := by
      by_contra hne
      exact absurd hhi (not_lt.mpr (B_local_support ht hne).1)
    have hBbot : B t 0 k x = 0 := by
      by_contra hne
      have h := (B_local_support ht hne).2
      rw [Nat.zero_add] at h
      exact absurd h (not_lt.mpr hlo)
    rw [← Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib,
      show m - k = m - (k + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ', hBtop, hBbot, mul_zero, mul_zero, add_zero, add_zero] at hIH
    simp only [B, show ∀ i : ℕ, i + k + 2 = i + 1 + k + 1 by omega, Finset.sum_add_distrib]
    exact hIH

/-- Z1a. A repeated knot `t i = t (i + 1)` makes the degree-0 basis function
`B t i 0` zero. -/
theorem B_zero_of_repeated {t : ℕ → ℝ} {i : ℕ}
    (h : t i = t (i + 1)) : B t i 0 = 0 := by
  funext x
  have hfalse : ¬ (t i ≤ x ∧ x < t (i + 1)) := by
    rw [h]
    exact fun p => lt_irrefl _ (lt_of_le_of_lt p.1 p.2)
  simp only [B, Pi.zero_apply, ite_eq_right hfalse]

/-- Z1b. The left recursion term is zero when its knot-span denominator
`t (i + k + 1) - t i` is zero, regardless of its numerator. -/
theorem B_empty_denom_left {t : ℕ → ℝ} {i k : ℕ} {x : ℝ}
    (h : t i = t (i + k + 1)) :
    (x - t i) / (t (i + k + 1) - t i) * B t i k x = 0 := by
  have hd : t (i + k + 1) - t i = 0 := by rw [← h, sub_self]
  simp [hd]

end MathlibExt.Interpolation.BSpline

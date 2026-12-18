/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.IrwinSeriesMeasuresComplementaryMomentRecurrenceProperties
import MathlibExt.NumberTheory.Digits.IrwinSeriesSums

/-! # Tests for `MathlibExt.NumberTheory.Digits.IrwinSeriesSums` -/

namespace MathlibExtTest.NumberTheory.Digits.IrwinSeriesSums

open Filter MetaMathlibExt
open MathlibExt.Analysis.Series.RiemannRearrangementWanted (OrderedHasSum orderedHasSum_iff)

private noncomputable def binaryOrd : ℕ → ℕ → ℝ
  | 0, 0 => 2
  | 0, _ + 1 => 0
  | j + 1, m =>
    (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * binaryOrd j (m - i)) /
      ((2 : ℝ) ^ (m + 1) - 2 + 1)

private theorem binaryOrd_rec : OrdinaryMomentRecurrence 2 1 binaryOrd := by
  have hdps (i : ℕ) (hi : 1 ≤ i) : digitPowerSum 2 1 i = 0 := by
    have hi0 : i ≠ 0 := by omega
    norm_num [digitPowerSum, Finset.sum_range_succ, hi0]
  refine ⟨rfl, ?_, ?_⟩
  · intro m hm
    rcases m with _ | m
    · omega
    · simp only [binaryOrd, mul_zero]
      symm
      exact Finset.sum_eq_zero fun i hi => by
        rw [hdps i (Finset.mem_Icc.mp hi).1]
        ring
  · intro j hj m
    rcases j with _ | j
    · omega
    · have hsum : (∑ i ∈ Finset.Icc 1 m,
          (Nat.choose m i : ℝ) * digitPowerSum 2 1 i * binaryOrd (j + 1) (m - i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [hdps i (Finset.mem_Icc.mp hi).1]
          ring
      have hc : (2 : ℝ) ^ (m + 1) - 2 + 1 ≠ 0 := by
        have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 m)
        linarith
      have hrhs : (∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) * ((1 : ℕ) : ℝ) ^ i * binaryOrd (j + 1 - 1) (m - i)) =
          ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * binaryOrd j (m - i) := by
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hsum, zero_add, hrhs]
      simp only [Nat.cast_ofNat]
      rw [binaryOrd]
      exact mul_div_cancel₀ _ hc

private theorem irwinSum_two_one_zero_eq : irwinSum 2 1 0 = 0 := by
  have hord := irwinSum_orderedHasSum_alternating 2 1 (by decide) (by decide)
    binaryOrd binaryOrd_rec 0 1 (by decide)
  have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  have hcnt : ¬ digitCount 2 1 1 ≤ 0 := by decide
  simp only [Nat.sub_self, pow_zero, pow_one, Finset.Ico_self, Finset.sum_empty, sub_zero,
    hIco, Finset.sum_singleton, hcnt, ↓reduceIte, mul_zero, ite_self] at hord
  exact tendsto_nhds_unique ((orderedHasSum_iff _ _).1 hord)
    (by simp only [Finset.sum_const_zero]; exact tendsto_const_nhds)

private theorem irwinSum_two_one_one_pos : 0 < irwinSum 2 1 1 := by
  have h := irwinSum_strictAnti_and_tendsto 2 1 (by decide) (by decide)
  have hlog : 0 < (2 : ℝ) * Real.log 2 :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 h.2.2).1 0 hlog)
  have hpos : 0 < irwinSum 2 1 (N + 1) := hN (N + 1) (Nat.le_succ N)
  by_cases hN0 : N = 0
  · subst hN0
    exact hpos
  · exact hpos.trans (h.1 (by decide) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by omega)) (by omega))

-- Positive test: Theorem 1 evaluates `irwinSum 2 1 0 = 0`.
example : irwinSum 2 1 0 = 0 := irwinSum_two_one_zero_eq

-- Positive test: Theorem 2 evaluates `irwinSum 2 1 1 = 2` from any complementary moment family.
example (v : ℕ → ℕ → ℝ) (hv : ComplementaryMomentRecurrence 2 1 v) :
    irwinSum 2 1 1 = 2 := by
  have hpos := irwinSum_hasSum_positive 2 1 (by decide) (by decide) v hv 1 1 (by decide)
  have hv0 : ∀ m, 1 ≤ m → v 0 m = 2 := fun m hm =>
    ((complementaryMomentRecurrence_properties 2 1 (by decide) (by decide) v hv).2.2.1 0 m
      hm).1 ⟨rfl, rfl, rfl⟩
  have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  have hcnt : digitCount 2 1 1 = 1 := by decide
  simp only [Nat.sub_self, pow_zero, pow_one, Finset.Ico_self, Finset.sum_empty, sub_zero,
    hIco, Finset.sum_singleton, hcnt, le_refl, ↓reduceIte, Nat.cast_one] at hpos
  have hcongr : (fun m : ℕ => if 1 ≤ m then v 0 m / ((1 : ℝ) + 1) ^ (m + 1) else 0) =
      fun m : ℕ => (1 / 2 : ℝ) ^ m - if m = 0 then 1 else 0 := by
    funext m
    cases m with
    | zero => simp
    | succ m =>
      rw [ite_eq_left (by omega : 1 ≤ m + 1), hv0 (m + 1) (by omega),
        ite_eq_right (Nat.succ_ne_zero m), sub_zero,
        show (1 : ℝ) + 1 = 2 by norm_num, pow_succ', one_div, inv_pow]
      field_simp
  have hgeom : HasSum (fun m : ℕ => (1 / 2 : ℝ) ^ m - if m = 0 then (1 : ℝ) else 0) 1 := by
    have hs := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).sub
      (hasSum_ite_eq 0 (1 : ℝ))
    have hsum_val : (1 - (1 / 2 : ℝ))⁻¹ - 1 = 1 := by norm_num
    rwa [hsum_val] at hs
  rw [hcongr] at hpos
  have heq := hpos.unique hgeom
  norm_num at heq
  linarith

-- Positive test: Proposition 1 gives strict monotonicity (for `d = 0` and `d ≠ 0`) and the limit.
example :
    irwinSum 10 0 2 < irwinSum 10 0 0 ∧
      irwinSum 10 3 2 < irwinSum 10 3 1 ∧
      Tendsto (irwinSum 2 1) atTop (nhds ((2 : ℝ) * Real.log 2)) := by
  have h1 := irwinSum_strictAnti_and_tendsto 10 0 (by decide) (by decide)
  have h2 := irwinSum_strictAnti_and_tendsto 10 3 (by decide) (by decide)
  have h3 := irwinSum_strictAnti_and_tendsto 2 1 (by decide) (by decide)
  refine ⟨h1.2.1 rfl (by decide : 0 < 2), ?_, by simpa only [Nat.cast_ofNat] using h3.2.2⟩
  exact h2.1 (by decide) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by decide))
    (by decide : 1 < 2)

-- Negative test: when `d ≠ 0`, monotonicity fails at `k = 0` (`1 ≤ k` cannot be dropped).
example : ¬ StrictAnti (irwinSum 2 1) := by
  intro hanti
  have hlt := hanti (by decide : 0 < 1)
  linarith [irwinSum_two_one_zero_eq, irwinSum_two_one_one_pos]

-- Negative test: the `1 ≤ l` hypothesis in Theorems 1 and 2 cannot be dropped (`l = 0` fails).
example :
    ¬ OrderedHasSum
        (fun m : ℕ =>
          if 1 ≤ m then
            (-1 : ℝ) ^ m *
              ∑ n ∈ Finset.Ico (2 ^ (0 - 1)) (2 ^ 0),
                if digitCount 2 1 n ≤ 1 then
                  binaryOrd (1 - digitCount 2 1 n) m / (n : ℝ) ^ (m + 1)
                else 0
          else 0)
        (irwinSum 2 1 1 -
          (∑ n ∈ Finset.Ico 1 (2 ^ (0 - 1)),
            if digitCount 2 1 n = 1 then (1 : ℝ) / n else 0) -
          (2 : ℝ) *
            ∑ n ∈ Finset.Ico (2 ^ (0 - 1)) (2 ^ 0),
              if digitCount 2 1 n ≤ 1 then (1 : ℝ) / n else 0) ∧
      ∀ (v : ℕ → ℕ → ℝ),
        ¬ HasSum
          (fun m : ℕ =>
            if 1 ≤ m then
              ∑ n ∈ Finset.Ico (2 ^ (0 - 1)) (2 ^ 0),
                if digitCount 2 1 n ≤ 1 then
                  v (1 - digitCount 2 1 n) m / ((n : ℝ) + 1) ^ (m + 1)
                else 0
            else 0)
          (irwinSum 2 1 1 -
            (∑ n ∈ Finset.Ico 1 (2 ^ (0 - 1)),
              if digitCount 2 1 n = 1 then (1 : ℝ) / n else 0) -
            (2 : ℝ) *
              ∑ n ∈ Finset.Ico (2 ^ (0 - 1)) (2 ^ 0),
                if digitCount 2 1 n ≤ 1 then (1 : ℝ) / ((n : ℝ) + 1) else 0) := by
  refine ⟨?_, fun v hv => ?_⟩
  · intro hord
    simp only [Nat.zero_sub, pow_zero, Finset.Ico_self, Finset.sum_empty, mul_zero,
      ite_self, sub_zero] at hord
    have heq := tendsto_nhds_unique ((orderedHasSum_iff _ _).1 hord)
      (by simp only [Finset.sum_const_zero]; exact tendsto_const_nhds)
    linarith [irwinSum_two_one_one_pos]
  · simp only [Nat.zero_sub, pow_zero, Finset.Ico_self, Finset.sum_empty, mul_zero,
      ite_self, sub_zero] at hv
    have heq := hv.unique hasSum_zero
    linarith [irwinSum_two_one_one_pos]

end MathlibExtTest.NumberTheory.Digits.IrwinSeriesSums

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rounding the masses of a finite partition

The copies can be allocated without concentrating all rounding errors at one center.
Lower quotas round down the expected masses, while upper quotas ensure a multiplicative
bound even on sets of very small mass.
-/

open Finset

namespace MathlibExt.GraphTheory.RamseyTuranK4

private theorem fill_quota {ι : Type*} [Fintype ι] (lo hi : ι → ℕ) (hh : ∀ i, lo i ≤ hi i)
    (k : ℕ) (hk : (∑ i, lo i) + k ≤ ∑ i, hi i) :
    ∃ m : ι → ℕ, (∀ i, lo i ≤ m i ∧ m i ≤ hi i) ∧ ∑ i, m i = (∑ i, lo i) + k := by
  classical
  induction k with
  | zero => exact ⟨lo, fun i ↦ ⟨le_rfl, hh i⟩, by omega⟩
  | succ k ih =>
    obtain ⟨m, hm, hs⟩ := ih (by omega)
    have hroom : ∃ i, m i < hi i := by
      by_contra! h
      have hle := sum_le_sum (s := (univ : Finset ι)) fun i _ ↦ h i
      omega
    obtain ⟨j, hj⟩ := hroom
    refine ⟨fun i ↦ m i + if i = j then 1 else 0, ?_, ?_⟩
    · intro i
      by_cases h : i = j
      · subst i
        simpa using And.intro ((hm j).1.trans (Nat.le_succ _)) (Nat.succ_le_of_lt hj)
      · simpa [h] using hm i
    · simp [sum_add_distrib, hs, Nat.add_assoc]

/-- **Integer allocation with multiplicative upper quotas.** For nonnegative weights $w_i$
summing to one on a finite set of at most $N$ indices, there are nonnegative integers $m_i$
summing to $N$ such that $\lfloor Nw_i\rfloor\le m_i\le 2Nw_i$ for every index. -/
public theorem exists_rounded_weights {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {N : ℕ} (hN : Fintype.card ι ≤ N) :
    ∃ m : ι → ℕ, (∑ i, m i) = N ∧ ∀ i, ⌊N * w i⌋₊ ≤ m i ∧ (m i : ℝ) ≤ 2 * N * w i := by
  classical
  let lo (i : ι) := ⌊N * w i⌋₊
  let hi (i : ι) := ⌊2 * N * w i⌋₊
  have hlo : (∑ i, lo i) ≤ N := by
    exact_mod_cast (calc
      (∑ i, (lo i : ℝ)) ≤ ∑ i, N * w i := sum_le_sum fun i _ ↦ Nat.floor_le (by positivity [hw i])
      _ = N := by rw [← mul_sum, hs, mul_one])
  have hhi : N ≤ ∑ i, hi i := by
    have hle := sum_le_sum (s := (univ : Finset ι)) fun i _ ↦
      (Nat.lt_floor_add_one (2 * N * w i)).le
    change (∑ i, 2 * N * w i) ≤ ∑ i, ((hi i : ℝ) + 1) at hle
    rw [← mul_sum, hs, mul_one, sum_add_distrib] at hle
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hle
    have hcard : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hN
    exact_mod_cast (show (N : ℝ) ≤ ∑ i, (hi i : ℝ) by linarith)
  have hul (i : ι) : lo i ≤ hi i := by
    apply Nat.floor_mono
    nlinarith only [mul_nonneg (Nat.cast_nonneg N) (hw i)]
  obtain ⟨m, hm, hsum⟩ := fill_quota lo hi hul (N - ∑ i, lo i) (by omega)
  refine ⟨m, by omega, fun i ↦ ⟨(hm i).1, ?_⟩⟩
  exact (Nat.cast_le.mpr (hm i).2).trans (Nat.floor_le (by positivity [hw i]))

end MathlibExt.GraphTheory.RamseyTuranK4

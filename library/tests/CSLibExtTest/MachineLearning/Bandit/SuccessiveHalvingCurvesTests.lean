/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.SuccessiveHalvingCurves

/-!
# Tests for successive halving on training curves

Three arms with the limits $0, 1/2, 1$ and the adversarial curves $\ell_0(t) = 1/t$,
$\ell_1(t) = 1/2 - 1/t$, $\ell_2(t) = 1 - 1/t$, within $g(t) = 1/t$ of their limits.

* The constant $H = 5$ satisfies the hypothesis on the gaps.
* Two rounds, with $4$ and then $5$ units of training, keep the best arm $0$ alone, whatever the
  choice at ties (at $t = 4$ the arms $0$ and $1$ have the same loss $1/4$).
* The least training satisfying $m_r k_r \ge 10$ is $4$ and $5$ units per arm, in total $22$ units,
  below the bound $23$.

For $n + 1$ arms with the limits $j / n$ and $g(t) = 1 / t$, the constant $H = 2n + 1$ satisfies
the hypothesis on the gaps.
-/

open Finset Cslib.MachineLearning.Bandit.SequentialHalving
  Cslib.MachineLearning.Bandit.SuccessiveHalvingCurves

namespace CSLibExtTest.MachineLearning.Bandit.SuccessiveHalvingCurves

/-- The limits of the three arms. -/
noncomputable def lim : Fin 3 → ℝ := ![0, 1 / 2, 1]

/-- The adversarial curves: the best arm approaches from above, the others from below. -/
noncomputable def curve (i : Fin 3) (t : ℕ) : ℝ := lim i + ![1, -1, -1] i / t

/-- The curves are within `1 / t` of their limits. -/
theorem curve_near (i : Fin 3) (t : ℕ) (ht : 1 ≤ t) : |curve i t - lim i| ≤ 1 / (t : ℝ) := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  fin_cases i <;> simp [curve, abs_div, abs_of_pos htr]

/-- **The constant $H = 5$.** For all $m, t \ge 1$ with $m t \ge 5$, fewer than $m$ arms other
than $0$ have a gap at most $2 / t$. -/
theorem gap_count (m t : ℕ) (hm : 0 < m) (ht : 1 ≤ t) (hmt : 5 ≤ m * t) :
    (univ.filter fun j : Fin 3 => j ≠ 0 ∧ lim j - lim 0 ≤ 2 * (1 / (t : ℝ))).card < m := by
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hcard : (univ.filter fun j : Fin 3 => j ≠ 0 ∧ lim j - lim 0 ≤ 2 * (1 / (t : ℝ))).card =
      (if (1 / 2 : ℝ) ≤ 2 / t then 1 else 0) + (if (1 : ℝ) ≤ 2 / t then 1 else 0) := by
    rw [card_filter, Fin.sum_univ_three]
    simp [lim, div_eq_mul_inv]
  rw [hcard]
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · interval_cases m
    · -- One arm: `t ≥ 5`, so no gap is at most `2 / t`.
      have ht5 : (5 : ℝ) ≤ t := by exact_mod_cast (by omega : 5 ≤ t)
      have h1 : ¬ (1 / 2 : ℝ) ≤ 2 / t := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      have h2 : ¬ (1 : ℝ) ≤ 2 / t := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      simp only [h1, h2, ↓reduceIte]
      omega
    · -- Two arms: `t ≥ 3`, so the gap `1` is not at most `2 / t`.
      have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (by omega : 3 ≤ t)
      have h2 : ¬ (1 : ℝ) ≤ 2 / t := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      simp only [h2, ↓reduceIte, add_zero]
      split_ifs <;> omega
  · split_ifs <;> omega

/-- The training schedule: `4` units in the first round, `5` afterwards. -/
def sched (r : ℕ) : ℕ := if r = 0 then 4 else 5

/-- `⌈log₂ 3⌉ = 2` rounds, with `3` and then `2` arms. -/
theorem schedule_three : numPhases 3 = 2 ∧ survivorCount 3 0 = 3 ∧ survivorCount 3 1 = 2 := by
  refine ⟨?_, rfl, rfl⟩
  unfold numPhases
  decide

/-- **Two rounds find the best arm.** With $4$ units of training in the first round and $5$ in the
second, every sequence of halvings by the curves ends with the arm $0$ alone. -/
theorem finds_best (A : ℕ → Finset (Fin 3)) (hA0 : A 0 = univ)
    (hA : ∀ r < numPhases 3, IsHalving (fun i => curve i (sched r)) (A r) (A (r + 1))) :
    A 2 = {0} := by
  have h := halving_curves (ℓ := curve) (ν := lim) (g := fun t => 1 / (t : ℝ)) (star := 0)
    (H := 5) (k := fun r => sched r) curve_near gap_count ?_ hA0 hA
  · rwa [schedule_three.1] at h
  · intro r hr
    rw [schedule_three.1] at hr
    interval_cases r <;> simp [survivorCount, sched]

/-- **The training, exactly.** The least training per arm satisfying $m_r k_r \ge 10$ is $4$ units
in the first round and $5$ in the second, in total $22$ units, at most the bound $23$. -/
theorem training_three :
    ∑ r ∈ range (numPhases 3), survivorCount 3 r *
        ((2 * 5 + survivorCount 3 r - 1) / survivorCount 3 r) = 22 ∧
      22 ≤ 2 * 5 * numPhases 3 + (2 * (3 - 1) - (Nat.digits 2 (3 - 1)).sum) := by
  have h := (halving_training 3 5).2
  have hs : ∑ r ∈ range (numPhases 3), survivorCount 3 r *
      ((2 * 5 + survivorCount 3 r - 1) / survivorCount 3 r) = 22 := by
    rw [schedule_three.1]
    decide
  exact ⟨hs, hs ▸ h⟩

/-- **Evenly spread limits.** For $n\ge1$ and $n+1$ arms with limits $j/n$ and envelope $1/t$, the
constant $H=2n+1$ satisfies the gap condition: for $m,t\ge1$ with $mt\ge2n+1$, fewer than $m$ arms
other than $0$ have $j/n\le2/t$. -/
theorem spread_gap_count (n m t : ℕ) (ht : 1 ≤ t) (hmt : 2 * n + 1 ≤ m * t) :
    (univ.filter fun j : Fin (n + 1) =>
      j ≠ 0 ∧ (j : ℝ) / n - ((0 : Fin (n + 1)) : ℕ) / n ≤ 2 * (1 / (t : ℝ))).card < m := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  -- The counted arms have indices in `[1, ⌊2n / t⌋]`.
  have hsub : ((univ.filter fun j : Fin (n + 1) =>
      j ≠ 0 ∧ (j : ℝ) / n - ((0 : Fin (n + 1)) : ℕ) / n ≤ 2 * (1 / (t : ℝ))).map
        Fin.valEmbedding) ⊆ Icc 1 (2 * n / t) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
    obtain ⟨-, hj0, hjle⟩ := mem_filter.1 hj
    have hj1 : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hj0 (Fin.ext h)
    have hn : 0 < n := by
      have := j.isLt
      omega
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, sub_zero] at hjle
    have : ((j : ℕ) : ℝ) * t ≤ 2 * n := by
      rw [div_le_iff₀ hnr] at hjle
      have := mul_le_mul_of_nonneg_right hjle htr.le
      field_simp at this
      linarith
    have hjt : (j : ℕ) * t ≤ 2 * n := by exact_mod_cast this
    exact mem_Icc.2 ⟨hj1, (Nat.le_div_iff_mul_le (by omega)).2 hjt⟩
  have h1 := card_le_card hsub
  rw [card_map, Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 : 2 * n / t < m := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  omega

end CSLibExtTest.MachineLearning.Bandit.SuccessiveHalvingCurves

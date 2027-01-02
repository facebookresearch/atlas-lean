/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The doubling trick

Rounds $t = 0, 1, 2, \dots$ are grouped into epochs: epoch $j$ consists of the $2^j$ rounds
$2^j - 1, \dots, 2^{j+1} - 2$. If the per-round quantities $r_t$, for instance a learner's loss
minus a comparator's loss, add up to at most $c \sqrt{2^j}$ over every initial segment of every
epoch $j$, as for a learner restarted at the start of each epoch and tuned for its length, then
they add up to at most $(2 + \sqrt 2)\, c \sqrt T$ over the first $T \ge 1$ rounds, for every $T$.

## Main results

* The first $2^M - 1$ rounds are the disjoint union of the epochs $j < M$.
* The doubling-trick bound.

`CSLibExt.MachineLearning.DyadicHedge` proves this bound for multiplicative weights restarted on
the same epochs; the statement here is for any real sequence.

## References

* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press,
  2006 (not read; unverified), as background for the doubling trick.
-/

@[expose] public section

namespace Cslib.MachineLearning.DoublingTrick

open Finset Real

-- The rounds before epoch `M` are the epochs `j < M`.
theorem sum_range_two_pow_eq_sum_epochs (r : ℕ → ℝ) (M : ℕ) :
    ∑ t ∈ range (2 ^ M - 1), r t = ∑ j ∈ range M, ∑ t ∈ Ico (2 ^ j - 1) (2 ^ (j + 1) - 1), r t := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ← ih, range_eq_Ico, range_eq_Ico]
    have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have hle : 2 ^ M - 1 ≤ 2 ^ (M + 1) - 1 := by rw [pow_succ]; omega
    rw [sum_Ico_consecutive _ (Nat.zero_le _) hle]

-- `√(2 ^ j) = √2 ^ j`.
private theorem sqrt_two_pow (j : ℕ) : √((2 : ℝ) ^ j) = √2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- **The doubling trick.** Group the rounds $t = 0, 1, 2, \dots$ into epochs, epoch $j \ge 0$
consisting of the $2^j$ rounds $2^j - 1, \dots, 2^{j+1} - 2$. Let $r_0, r_1, \dots$ and $c$ be
real numbers such that, for every epoch $j$ and every $k$ with $0 \le k \le 2^j$, the sum of $r_t$
over the first $k$ rounds of epoch $j$ is at most $c \sqrt{2^j}$:

$$\sum_{t = 2^j - 1}^{2^j + k - 2} r_t \le c \sqrt{2^j}.$$

Then for every $T \ge 1$,

$$\sum_{t = 0}^{T - 1} r_t \le (2 + \sqrt 2)\, c \sqrt T.$$

Source: derived here. Background: N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and
Games*, Cambridge University Press, 2006 (not read; unverified). -/
theorem sum_range_le_of_epoch_bounds (r : ℕ → ℝ) (c : ℝ)
    (h : ∀ j k, k ≤ 2 ^ j → ∑ t ∈ Ico (2 ^ j - 1) (2 ^ j - 1 + k), r t ≤ c * √((2 : ℝ) ^ j))
    {T : ℕ} (hT : 1 ≤ T) : ∑ t ∈ range T, r t ≤ (2 + √2) * c * √T := by
  -- `c ≥ 0`, from the empty initial segment of epoch `0`
  have hc : 0 ≤ c := by
    have := h 0 0 (Nat.zero_le _)
    simp only [pow_zero, Nat.sub_self, add_zero, Ico_self, sum_empty, sqrt_one, mul_one] at this
    exact this
  set M := Nat.log 2 T with hM
  have hlo : 2 ^ M ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hhi : T < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  -- split off the epochs before `M` and the initial segment of epoch `M`
  have hsplit : ∑ t ∈ range T, r t = ∑ j ∈ range M, ∑ t ∈ Ico (2 ^ j - 1) (2 ^ (j + 1) - 1), r t +
      ∑ t ∈ Ico (2 ^ M - 1) (2 ^ M - 1 + (T - (2 ^ M - 1))), r t := by
    rw [← sum_range_two_pow_eq_sum_epochs, range_eq_Ico, range_eq_Ico,
      show 2 ^ M - 1 + (T - (2 ^ M - 1)) = T by omega,
      sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]
  have hfull : ∀ j ∈ range M, ∑ t ∈ Ico (2 ^ j - 1) (2 ^ (j + 1) - 1), r t ≤ c * √2 ^ j := by
    intro j _
    have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have := h j (2 ^ j) le_rfl
    rwa [show 2 ^ j - 1 + 2 ^ j = 2 ^ (j + 1) - 1 by rw [pow_succ]; omega, sqrt_two_pow] at this
  have hlast := h M (T - (2 ^ M - 1)) (by rw [pow_succ] at hhi; omega)
  rw [sqrt_two_pow] at hlast
  -- the geometric sum
  have hs : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgeom : ∑ j ∈ range (M + 1), √2 ^ j ≤ √2 / (√2 - 1) * √2 ^ M := by
    rw [geom_sum_eq hs.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith),
      pow_succ]
    linarith [pow_pos (by linarith : (0 : ℝ) < √2) M]
  have hratio : √2 / (√2 - 1) = 2 + √2 := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_eq_iff (by linarith)]
    nlinarith
  have hpowM : √2 ^ M ≤ √(T : ℝ) := by
    rw [← sqrt_two_pow]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hlo)
  calc ∑ t ∈ range T, r t
      ≤ ∑ j ∈ range M, c * √2 ^ j + c * √2 ^ M := by
        rw [hsplit]
        exact add_le_add (sum_le_sum hfull) hlast
    _ = c * ∑ j ∈ range (M + 1), √2 ^ j := by rw [sum_range_succ, mul_add, mul_sum]
    _ ≤ c * ((2 + √2) * √(T : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        rw [← hratio]
        exact hgeom.trans (mul_le_mul_of_nonneg_left hpowM (by positivity))
    _ = (2 + √2) * c * √T := by ring

end Cslib.MachineLearning.DoublingTrick

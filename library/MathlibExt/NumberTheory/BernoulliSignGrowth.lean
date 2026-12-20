/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Alternating sign and growth of the even Bernoulli numbers

## References

* B. C. Kellner, [*On irregular prime power divisors of the Bernoulli numbers*](https://arxiv.org/abs/math/0409223v4),
  §1, equation (1.1), p. 1, and the growth estimate after (1.5), p. 2.
-/

namespace MetaMathlibExt

open Filter Real
open scoped Topology

private lemma zeta_bound {n : ℕ} (hn : 0 < n) :
    1 ≤ ((2*π)^(2*n) / (2*n).factorial) * ((-1 : ℝ)^(n+1) * bernoulli (2*n)) / 2 := by
  have h := hasSum_zeta_nat hn.ne'
  have he := h.summable.le_tsum 1 (by intros; positivity)
  rw [h.tsum_eq] at he
  simp only [Nat.cast_one,one_pow,div_one] at he
  have htwo : (2 : ℝ)^(2*n) = 2^(2*n-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [mul_pow,htwo]
  convert he using 1; ring

/-- **Sign of the even Bernoulli numbers.** For each positive integer $n$, the rational number
$(-1)^{n+1}B_{2n}$ is strictly positive.

Source: B. C. Kellner, [*On irregular prime power divisors of the Bernoulli numbers*](https://arxiv.org/abs/math/0409223v4),
§1, immediately before (1.1), p. 1. -/
public theorem bernoulli_even_signed_pos {n : ℕ} (hn : 0 < n) :
    0 < (-1 : ℚ)^(n+1) * bernoulli (2*n) := by
  have h := zeta_bound hn
  have ht : 0 < (2*π)^(2*n) / (2*n).factorial := by positivity
  have hh : 0 < (-1 : ℝ)^(n+1) * bernoulli (2*n) := by
    by_contra! he; have := mul_nonpos_of_nonneg_of_nonpos ht.le he; linarith
  exact_mod_cast hh

/-- **Growth of the even Bernoulli numbers.** As $n$ tends to infinity through the natural
numbers, the absolute value of $B_{2n}$ tends to infinity.

Source: B. C. Kellner, [*On irregular prime power divisors of the Bernoulli numbers*](https://arxiv.org/abs/math/0409223v4),
§1, (1.1), p. 1, and the lower bound after (1.5), p. 2. -/
public theorem tendsto_abs_bernoulli_even :
    Tendsto (fun n : ℕ ↦ |(bernoulli (2*n) : ℝ)|) atTop atTop := by
  let f := fun n : ℕ ↦ (2*π)^(2*n) / (2*n).factorial
  have hlim : Tendsto f atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (2*π)).comp (by
      apply tendsto_atTop_mono (f := id) (fun n ↦ by dsimp; omega) tendsto_id)
  have hpos : ∀ n, 0 < f n := fun n ↦ by dsimp [f]; positivity
  have hinv := (tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hpos⟩ :
    Tendsto f atTop (nhdsWithin 0 (Set.Ioi 0))).inv_tendsto_nhdsGT_zero
  apply tendsto_atTop_mono' atTop _ hinv
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h := zeta_bound hn
  have hs : 0 < (-1 : ℝ)^(n+1) * bernoulli (2*n) := by exact_mod_cast bernoulli_even_signed_pos hn
  have ha := abs_of_pos hs
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at ha
  change (f n)⁻¹ ≤ _
  rw [inv_le_iff_one_le_mul₀ (hpos n)]
  rw [mul_comm]
  change 1 ≤ ((2*π)^(2*n) / (2*n).factorial) * _
  rw [ha]; linarith

end MetaMathlibExt

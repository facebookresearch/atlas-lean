/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.AdaptiveSupermartingale

/-!
# Tests for supermartingales along an adaptive discrete process

Fair coins, each new coordinate a fair coin whatever the history:

* every history of length $k$ has probability $2^{-k}$;
* the number of heads minus $k/2$ is a martingale, so it is a submartingale and its negative is
  a supermartingale.

The third example assumes the martingale property, which the second example proves;
every other hypothesis is proved.
-/

namespace MathlibExtTest.Probability.AdaptiveSupermartingaleTests

open ProbabilityTheory.AdaptiveCount
open scoped ENNReal

-- A fair coin.
private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

-- The kernel that draws a fair coin at every step.
private noncomputable def coins (n : ℕ) : (t : Fin n) → (Fin t → Bool) → PMF Bool :=
  fun _ _ ↦ coin

-- The number of heads minus half the length.
private noncomputable def heads : (k : ℕ) → (Fin k → Bool) → ℝ :=
  fun k h ↦ (∑ j, if h j then (1 : ℝ) else 0) - k / 2

/-- Every history of $k$ fair coins has probability $2^{-k}$. -/
example (n k : ℕ) (hk : k ≤ n) (h : Fin k → Bool) : historyLaw (coins n) k hk h = 2⁻¹ ^ k := by
  rw [historyLaw_apply]
  simp [coins, coin, PMF.ofFintype_apply]

/-- The number of heads minus half the length is a martingale. -/
example (n : ℕ) : IsMartingale (coins n) heads := by
  rw [isMartingale_iff]
  intro k hk h _
  refine ⟨Summable.of_finite, ?_⟩
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [coins, coin, PMF.ofFintype_apply, heads, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  push_cast
  ring

/-- Hence it is a submartingale, and its negative is a supermartingale. -/
example (n : ℕ) (hm : IsMartingale (coins n) heads) :
    IsSupermartingale (coins n) (fun k h ↦ -heads k h) :=
  (isSubmartingale_neg_iff _ _).1 hm.2

end MathlibExtTest.Probability.AdaptiveSupermartingaleTests

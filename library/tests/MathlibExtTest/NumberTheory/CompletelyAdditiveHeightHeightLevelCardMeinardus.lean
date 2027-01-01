/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.NumberTheory.CompletelyAdditiveHeightHeightLevelCardMeinardus
import MathlibExt.NumberTheory.CompletelyAdditiveHeightHeightProfileIdentification

/-!
# Tests for the Meinardus asymptotics of height levels

For a height function `H`, let `Nₙ` count positive integers of height `n` and `πₖ` count primes
of height `k`. The hypotheses in each test are on the weights `πₖ`.
-/

open Filter MetaMathlibExt

section

variable {H : ℕ → ℕ} (hH : IsHeightFunction H) {C : ℝ} (hC : 0 < C) {G : ℂ → ℂ}

include hH hC

-- Under Meinardus' hypotheses with α = 1 and C > 0, log Nₙ ∼ π√(2Cn/3).
example (hM : MeinardusHypotheses (fun k => ({p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ)) 1 C G) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => Real.log (Nat.card {m : ℕ // 0 < m ∧ H m = n} : ℝ))
      (fun n : ℕ => Real.pi * √(2 * C * n / 3)) := by
  have h := (heightLevel_card_meinardus hH one_pos hC hM).2
  have hz : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]
    norm_cast
  refine h.congr_right (.of_forall fun n => ?_)
  norm_num [Real.Gamma_two, hz, ← Real.sqrt_eq_rpow]
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, div_pow, Real.sq_sqrt (show 0 ≤ C * (Real.pi ^ 2 / 6) by positivity),
    Real.sq_sqrt hC.le, Real.sq_sqrt n.cast_nonneg, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt zero_le_three]
  ring

variable {α : ℝ} (hα : 0 < α)
    (hM : MeinardusHypotheses (fun k => ({p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ)) α C G)

include hα hM

-- Under Meinardus' hypotheses with `α > 0` and `C > 0`, every sufficiently large height
-- is attained by a positive integer.
example : ∀ᶠ n in atTop, ∃ m, 0 < m ∧ H m = n := by
  obtain ⟨C₁, κ, hC₁, h⟩ := (heightLevel_card_meinardus hH hα hC hM).1
  have hpos := h.eventually_pos (by filter_upwards [eventually_gt_atTop 0] with n hn; positivity)
  filter_upwards [hpos] with n hn
  obtain ⟨⟨m, hm⟩⟩ := (Nat.card_pos_iff.mp (Nat.cast_pos.mp hn)).1
  exact ⟨m, hm⟩

-- Under Meinardus' hypotheses with `α > 0` and `C > 0`, `heightProfile_identification`
-- gives the cumulative prime profile: the sum of `πₖ` for `1 ≤ k ≤ ⌊x⌋₊` is asymptotic to
-- `(C / α) * x ^ α` as `x → ∞`.
example : Asymptotics.IsEquivalent atTop
    (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, {p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ))
    (fun x : ℝ => C / α * x ^ α) := by
  obtain ⟨C₁, κ, hC₁, h⟩ := (heightLevel_card_meinardus hH hα hC hM).1
  have hz : 0 < (riemannZeta (α + 1)).re := by
    simpa using riemannZeta_re_pos_of_one_lt (x := α + 1) (by linarith)
  have hg := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
  exact (heightProfile_identification hH hα hC hM hC₁ (by positivity) (by positivity)
    ((div_lt_one (by linarith)).mpr (by linarith)) h).2.2.2

end

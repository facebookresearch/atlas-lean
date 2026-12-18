/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.IntraFirmBargaining
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Tests for intra-firm bargaining and Shapley values

A firm with two workers produces `F(0) = 1`, `F(1) = 4` and `F(2) = 6`, and the outside wage is
`w = 1`. The firm's Shapley value is `π_2 = 8/3` and each worker's is `5/3`. The Stole–Zwiebel
payoffs are `5/2` for the firm and `2` and `3/2` for the two workers: they add up to `F(2)`, the
first worker gets more, and the firm gets less than its Shapley value, as the last worker's
marginal product `2` exceeds `w`.

With `F(0) = 1`, `F(1) = 3`, `F(2) = 4` and `w = 4/3` the last worker's marginal product is below
`w`, and every payoff is `4/3` in both solutions: the firm's Stole–Zwiebel payoff equals its
Shapley value in the firm–worker game, and so does each worker's.
-/

namespace MathlibExtTest.Economics.Labor.IntraFirmBargaining

open MathlibExt.Economics.IntraFirmBargaining MathlibExt.GameTheory.ShapleyValue
  MathlibExt.Economics.FirmWorkerGameWanted

private noncomputable abbrev F₁ : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then 4 else 6

private theorem F₁_pos : ∀ j ∈ Set.Icc 0 2, 0 < F₁ j := by
  intro j hj
  obtain ⟨-, h2⟩ := hj
  interval_cases j <;> norm_num [F₁]

private theorem F₁_mono : StrictMonoOn F₁ (Set.Icc 0 2) := by
  intro a ha b hb hab
  obtain ⟨-, ha2⟩ := ha
  obtain ⟨-, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num [F₁] at hab ⊢

private theorem F₁_concave : StrictAntiOn (fun j : ℕ => F₁ (j + 1) - F₁ j) (Set.Ico 0 2) := by
  intro a ha b hb hab
  obtain ⟨-, hb2⟩ := hb
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 1 := by omega
  norm_num [F₁]

-- The firm's Shapley value is `8/3` and each worker's is `5/3`.
example : shapleyFormula (firmWorkerGame 2 (by norm_num) F₁ F₁_pos F₁_mono F₁_concave 1
    (by norm_num)).1 none = 8 / 3 := by
  rw [(shapleyFormula_firmWorkerGame 2 _ F₁ F₁_pos F₁_mono F₁_concave 1 _).1]
  norm_num [shapleyFirmPayoff, F₁]

example (i : Fin 2) : shapleyFormula (firmWorkerGame 2 (by norm_num) F₁ F₁_pos F₁_mono
    F₁_concave 1 (by norm_num)).1 (some i) = 5 / 3 := by
  rw [(shapleyFormula_firmWorkerGame 2 _ F₁ F₁_pos F₁_mono F₁_concave 1 _).2 i]
  norm_num [shapleyFirmPayoff, F₁]

-- The Stole–Zwiebel payoffs: `5/2` for the firm, `2` and `3/2` for the workers.
example : szFirmPayoff F₁ 1 2 = 5 / 2 ∧ szWorkerPayoff F₁ 1 2 1 = 2 ∧
    szWorkerPayoff F₁ 1 2 2 = 3 / 2 := by
  norm_num [szFirmPayoff, szWorkerPayoff, szGains, F₁]

-- The firm's Stole–Zwiebel payoff is below its Shapley value.
example : szFirmPayoff F₁ 1 2 < shapleyFormula (firmWorkerGame 2 (by norm_num) F₁ F₁_pos F₁_mono
    F₁_concave 1 (by norm_num)).1 none :=
  (stoleZwiebel_payoffs 2 _ F₁ F₁_pos F₁_mono F₁_concave 1 _).2.2.2.2 le_rfl (by norm_num [F₁])

private noncomputable abbrev F₂ : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then 3 else 4

private theorem F₂_pos : ∀ j ∈ Set.Icc 0 2, 0 < F₂ j := by
  intro j hj
  obtain ⟨-, h2⟩ := hj
  interval_cases j <;> norm_num [F₂]

private theorem F₂_mono : StrictMonoOn F₂ (Set.Icc 0 2) := by
  intro a ha b hb hab
  obtain ⟨-, ha2⟩ := ha
  obtain ⟨-, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num [F₂] at hab ⊢

private theorem F₂_concave : StrictAntiOn (fun j : ℕ => F₂ (j + 1) - F₂ j) (Set.Ico 0 2) := by
  intro a ha b hb hab
  obtain ⟨-, hb2⟩ := hb
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 1 := by omega
  norm_num [F₂]

-- When the last worker's marginal product `1` is below `w = 4/3`, the firm's Stole–Zwiebel payoff
-- equals its Shapley value in the firm–worker game, and both are `4/3`.
example : szFirmPayoff F₂ (4 / 3) 2 = shapleyFormula (firmWorkerGame 2 (by norm_num) F₂ F₂_pos
      F₂_mono F₂_concave (4 / 3) (by norm_num)).1 none ∧
    szFirmPayoff F₂ (4 / 3) 2 = 4 / 3 := by
  rw [(shapleyFormula_firmWorkerGame 2 _ F₂ F₂_pos F₂_mono F₂_concave (4 / 3) _).1]
  norm_num [szFirmPayoff, shapleyFirmPayoff, F₂]

-- Each worker's Stole–Zwiebel payoff equals that worker's Shapley value too, as `G_2 = 0`.
example (i : Fin 2) : szWorkerPayoff F₂ (4 / 3) 2 (i + 1) = shapleyFormula (firmWorkerGame 2
    (by norm_num) F₂ F₂_pos F₂_mono F₂_concave (4 / 3) (by norm_num)).1 (some i) := by
  rw [(shapleyFormula_firmWorkerGame 2 _ F₂ F₂_pos F₂_mono F₂_concave (4 / 3) _).2 i]
  norm_num [szWorkerPayoff, szGains, szFirmPayoff, shapleyFirmPayoff, F₂]

end MathlibExtTest.Economics.Labor.IntraFirmBargaining

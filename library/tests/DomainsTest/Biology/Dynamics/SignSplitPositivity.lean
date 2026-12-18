/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SignSplitPositivity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the sign-split positivity rule

For the constant positive rate `g = 1` on `P = ℝ` with `Pos K = (0 < K)`, and
`m = 2`, `q = Δt = 1`, `ξ_n = 2`, `K = 1`, the gain update (`p = 0`) grows the
density while the loss update (`p = 1`) shrinks it toward zero, both staying
nonnegative; the Mickens denominator satisfies `0 < φ(1, 1) < 1`.

Source: Gianluca Gabbriellini, "Aphids, Ants and Ladybirds: a mathematical model
predicting their population dynamics", arXiv:1905.05244 (2019), Section 2
(continuous AAL model), Section 3 (NSFD rules, Definition 3.1 and Theorem 3.1,
worked example), Section 4 (stability of the discrete fixed points),
https://doi.org/10.48550/arXiv.1905.05244.
-/

namespace DomainsTest.Biology.SignSplitPositivity

open WantedExt.Biology.SignSplitPositivityWanted

private lemma phi_pos : 0 < mickensDenom 1 1 := by
  have h1 : (-(1 : ℝ) * 1) < 0 := by norm_num
  have hexp : Real.exp (-(1 : ℝ) * 1) < 1 := Real.exp_lt_one_iff.mpr h1
  unfold mickensDenom
  rw [div_one]
  linarith

private lemma f_zero (X : ℝ) :
    signSplitF 0 2 (fun _ K : ℝ => K) 2 X 1 = 2 ^ 2 * (1 : ℝ) := by
  norm_num [signSplitF]

private lemma f_one (X : ℝ) :
    signSplitF 1 2 (fun _ K : ℝ => K) 2 X 1 = -(2 ^ (2 - 1) * X * 1) := by
  norm_num [signSplitF]; ring

private lemma scheme_zero :
    (2 + 4 * mickensDenom 1 1 - 2) / mickensDenom 1 1 =
      signSplitF 0 2 (fun _ K : ℝ => K) 2 (2 + 4 * mickensDenom 1 1) 1 := by
  have hφne : mickensDenom 1 1 ≠ 0 := ne_of_gt phi_pos
  rw [f_zero, div_eq_iff hφne]
  ring

private lemma scheme_one :
    (2 / (1 + 2 * mickensDenom 1 1) - 2) / mickensDenom 1 1 =
      signSplitF 1 2 (fun _ K : ℝ => K) 2 (2 / (1 + 2 * mickensDenom 1 1)) 1 := by
  have hφne : mickensDenom 1 1 ≠ 0 := ne_of_gt phi_pos
  have h2φ : 0 ≤ 2 * mickensDenom 1 1 := mul_nonneg zero_le_two phi_pos.le
  have hD : (0 : ℝ) < 1 + 2 * mickensDenom 1 1 := by linarith
  have hDne : 1 + 2 * mickensDenom 1 1 ≠ 0 := ne_of_gt hD
  rw [f_one, div_eq_iff hφne]
  field_simp
  ring

private lemma applied_zero :
    0 < mickensDenom 1 1 ∧ mickensDenom 1 1 < 1 / 1 ∧
    (0 = 0 → 2 + 4 * mickensDenom 1 1 =
      2 + mickensDenom 1 1 * 1 * 2 ^ 2) ∧
    (0 = 1 → 2 + 4 * mickensDenom 1 1 =
      2 / (1 + mickensDenom 1 1 * 1 * 2 ^ (2 - 1))) ∧
    0 ≤ 2 + 4 * mickensDenom 1 1 ∧
    (0 = 1 → 2 + 4 * mickensDenom 1 1 ≤ 2) ∧
    (0 = 0 → 2 ≤ 2 + 4 * mickensDenom 1 1) :=
  sign_split_positivity (fun K : ℝ => 0 < K) 2 (by norm_num) 0 (Or.inl rfl)
    (fun _ K : ℝ => K) (fun _ _ hK => hK) 1 one_pos
    (fun ξ : ℝ => (-1 : ℝ) ^ (0 : ℕ) * ξ ^ (2 : ℕ) * (fun _ K : ℝ => K) ξ 1)
    (fun _ => rfl) 1 1 one_pos one_pos 2 (by norm_num)
    (2 + 4 * mickensDenom 1 1) scheme_zero

private lemma applied_one :
    0 < mickensDenom 1 1 ∧ mickensDenom 1 1 < 1 / 1 ∧
    (1 = 0 → 2 / (1 + 2 * mickensDenom 1 1) =
      2 + mickensDenom 1 1 * 1 * 2 ^ 2) ∧
    (1 = 1 → 2 / (1 + 2 * mickensDenom 1 1) =
      2 / (1 + mickensDenom 1 1 * 1 * 2 ^ (2 - 1))) ∧
    0 ≤ 2 / (1 + 2 * mickensDenom 1 1) ∧
    (1 = 1 → 2 / (1 + 2 * mickensDenom 1 1) ≤ 2) ∧
    (1 = 0 → 2 ≤ 2 / (1 + 2 * mickensDenom 1 1)) :=
  sign_split_positivity (fun K : ℝ => 0 < K) 2 (by norm_num) 1 (Or.inr rfl)
    (fun _ K : ℝ => K) (fun _ _ hK => hK) 1 one_pos
    (fun ξ : ℝ => (-1 : ℝ) ^ (1 : ℕ) * ξ ^ (2 : ℕ) * (fun _ K : ℝ => K) ξ 1)
    (fun _ => rfl) 1 1 one_pos one_pos 2 (by norm_num)
    (2 / (1 + 2 * mickensDenom 1 1)) scheme_one

/-- Gain update on a positive instance: the sign-split scheme grows the density
while keeping it nonnegative. -/
example : (2 : ℝ) ≤ 2 + 4 * mickensDenom 1 1 ∧ 0 ≤ 2 + 4 * mickensDenom 1 1 := by
  obtain ⟨_, _, _, _, hnn, _, hle0⟩ := applied_zero
  exact ⟨hle0 rfl, hnn⟩

/-- Loss update on a positive instance: the sign-split scheme shrinks the density
toward zero while keeping it nonnegative. -/
example : 0 ≤ 2 / (1 + 2 * mickensDenom 1 1) ∧
    2 / (1 + 2 * mickensDenom 1 1) ≤ 2 := by
  obtain ⟨_, _, _, _, hnn, hle1, _⟩ := applied_one
  exact ⟨hnn, hle1 rfl⟩

/-- Mickens denominator bounds on the instance `q = Δt = 1`. -/
example : 0 < mickensDenom 1 1 ∧ mickensDenom 1 1 < 1 / 1 := by
  obtain ⟨hφ, hφlt, _, _, _, _, _⟩ := applied_zero
  exact ⟨hφ, hφlt⟩

end DomainsTest.Biology.SignSplitPositivity

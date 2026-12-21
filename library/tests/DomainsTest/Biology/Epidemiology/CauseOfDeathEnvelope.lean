/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CauseOfDeathEnvelope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regressions for proportional rescaling to the all-cause envelope -/

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.CauseOfDeathEnvelope.Tests

open Finset

/-! ### Three causes scaled down to the envelope

The draws `d = (1, 2, 5)` sum to `8`, and the envelope `E = 4` halves every cause. -/

private theorem sum_d : ∑ c, ![(1 : ℝ), 2, 5] c = 8 := by
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  norm_num

private theorem sum_d_pos : 0 < ∑ c, ![(1 : ℝ), 2, 5] c := by
  rw [sum_d]
  norm_num

example : rescaleToEnvelope ![(1 : ℝ), 2, 5] 4 = ![1 / 2, 1, 5 / 2] := by
  ext c
  fin_cases c <;> simp [rescaleToEnvelope, sum_d] <;> norm_num

-- The corrected draws sum to the envelope.
example : ∑ c, rescaleToEnvelope ![(1 : ℝ), 2, 5] 4 c = 4 :=
  sum_rescaleToEnvelope sum_d_pos 4

-- The corrected cause fraction of the third cause is its uncorrected one, `(5 / 2) / 4 = 5 / 8`.
example : rescaleToEnvelope ![(1 : ℝ), 2, 5] 4 2 / 4 = 5 / 8 := by
  rw [(rescaleToEnvelope_preserves_fractions sum_d_pos).1 (by norm_num) 2, sum_d]
  simp

-- The ratio of the third cause to the first stays `5`.
example : rescaleToEnvelope ![(1 : ℝ), 2, 5] 4 2 / rescaleToEnvelope ![(1 : ℝ), 2, 5] 4 0 = 5 := by
  rw [(rescaleToEnvelope_preserves_fractions sum_d_pos).2.2 (by norm_num) 2 0]
  simp

/-! ### Three causes scaled up to the envelope

The envelope `E = 16` doubles every cause. -/

example : rescaleToEnvelope ![(1 : ℝ), 2, 5] 16 = ![2, 4, 10] := by
  ext c
  fin_cases c <;> simp [rescaleToEnvelope, sum_d] <;> norm_num

/-! ### A draw that already sums to the envelope is left as it is -/

example : rescaleToEnvelope ![(1 : ℝ), 2, 5] 8 = ![1, 2, 5] :=
  ((eq_rescaleToEnvelope_iff sum_d_pos).2 ⟨⟨1, (one_smul ℝ _).symm⟩, sum_d⟩).symm

/-! ### A zero envelope

Every corrected draw is `0`, and so is their sum, the envelope. -/

example : rescaleToEnvelope ![(1 : ℝ), 2, 5] 0 = 0 :=
  rescaleToEnvelope_zero_right _

example (c : Fin 3) : rescaleToEnvelope ![(1 : ℝ), 2, 5] 0 c = 0 :=
  (rescaleToEnvelope_preserves_fractions sum_d_pos).2.1 rfl c

example : ∑ c, rescaleToEnvelope ![(1 : ℝ), 2, 5] 0 c = 0 :=
  sum_rescaleToEnvelope sum_d_pos 0

/-! ### A cause with no deaths

The draws `d = (0, 3)` and the envelope `E = 6` give `(0, 6)`. The second cause takes the whole
envelope; the ratio to the first cause is `6 / 0 = 3 / 0 = 0`, with `x / 0 = 0`. -/

private theorem sum_d₀ : ∑ c, ![(0 : ℝ), 3] c = 3 := by
  simp [Fin.sum_univ_two]

example : rescaleToEnvelope ![(0 : ℝ), 3] 6 = ![0, 6] := by
  ext c
  fin_cases c <;> norm_num [rescaleToEnvelope]

example : rescaleToEnvelope ![(0 : ℝ), 3] 6 1 / rescaleToEnvelope ![(0 : ℝ), 3] 6 0 =
    (3 : ℝ) / 0 := by
  rw [(rescaleToEnvelope_preserves_fractions (by rw [sum_d₀]; norm_num)).2.2 (by norm_num) 1 0]
  simp

/-! ### One cause

With a single cause, the corrected draw is the envelope itself. -/

example (x E : ℝ) (hx : 0 < x) : rescaleToEnvelope ![x] E 0 = E := by
  simp only [rescaleToEnvelope, Fin.sum_univ_one, Matrix.cons_val_fin_one]
  exact mul_div_cancel₀ E hx.ne'

/-! ### Causes indexed by another finite type -/

example : rescaleToEnvelope (fun b : Bool => if b then (3 : ℝ) else 1) 2 true = 3 / 2 := by
  simp [rescaleToEnvelope]
  norm_num

/-! ### Uniqueness

The vector `(2, 1, 1)` sums to `4` but is not the corrected draw `(1 / 2, 1, 5 / 2)`, so it is not
proportional to `(1, 2, 5)`; the vector `2 • (1, 2, 5)` is proportional to `(1, 2, 5)` but sums to
`16`, so it is not the corrected draw either. -/

example : ¬ ∃ k : ℝ, ![(2 : ℝ), 1, 1] = k • ![1, 2, 5] := by
  intro hk
  have h := (eq_rescaleToEnvelope_iff (E := 4) sum_d_pos).2
    ⟨hk, by simp [Fin.sum_univ_three]; norm_num⟩
  have h0 := congrFun h 0
  simp [rescaleToEnvelope, sum_d] at h0
  norm_num at h0

example : (2 : ℝ) • ![(1 : ℝ), 2, 5] ≠ rescaleToEnvelope ![(1 : ℝ), 2, 5] 4 := by
  intro h
  have hs := ((eq_rescaleToEnvelope_iff sum_d_pos).1 h).2
  simp [Fin.sum_univ_three] at hs
  norm_num at hs

/-! ### Draws that sum to `0`

With no deaths from any cause, the corrected draws sum to `0`, not to the envelope `1`, and no
vector proportional to the draws sums to `1`: the hypothesis `0 < ∑ c, d c` cannot be dropped. -/

example : ∑ c, rescaleToEnvelope (0 : Fin 2 → ℝ) 1 c = 0 := by
  simp [rescaleToEnvelope]

example : ¬ ∃ v : Fin 2 → ℝ, (∃ k : ℝ, v = k • (0 : Fin 2 → ℝ)) ∧ ∑ c, v c = 1 := by
  rintro ⟨v, ⟨k, rfl⟩, hv⟩
  simp at hv

end Domains.Biology.Epidemiology.CauseOfDeathEnvelope.Tests

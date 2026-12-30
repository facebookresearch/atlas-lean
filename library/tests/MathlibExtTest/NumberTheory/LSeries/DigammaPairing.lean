/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.DigammaPairing
import Mathlib.Tactic.NormNum

open MetaMathlibExt.Tent

example (a σ v : ℝ) : primeTerm a σ v 0 = 0 := by simp [primeTerm]

example (h : RiemannHypothesis) (v : ℝ) :
    HasSum (fun j => gammaPair (1 / 10) (3 / 4) v j - primeTerm (1 / 10) (3 / 4) v j)
      (pairing (1 / 10) (3 / 4) v - mainTerm (1 / 10) (3 / 4) v) :=
  hasSum_pairing (by norm_num) h (by norm_num) (by norm_num) v

example (h : RiemannHypothesis) :
    pairing 1 (3 / 4) 1 + pairing 1 (3 / 4) (-1) ≤ 2 * pairing 1 (3 / 4) 0 :=
  pairing_add_neg_le (by norm_num) h (by norm_num) (by norm_num) 1

example (h : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) (hσ' : σ < 1) :
    2 * pairing (1 / 10) σ 0 ≤ Real.log (1 / (1 / 10)) + 3 / 2 :=
  pairing_zero_le (by norm_num) le_rfl h hσ hσ'

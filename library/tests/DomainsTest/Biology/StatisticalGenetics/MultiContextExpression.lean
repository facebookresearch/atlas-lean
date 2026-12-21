/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.MultiContextExpression
import Mathlib.Tactic.NormNum

open WantedExt.Biology.MultiContextExpressionWanted
open MeasureTheory ProbabilityTheory

namespace MultiContextExpressionTest

-- Each context is standardized, but the last context reverses the first two.
private def profile (p : Bool × Fin 3) : ℝ :=
  let x : ℝ := if p.2 = 2 then -1 else 1
  if p.1 then -x else x

example : 3 * (∑ i, shared profile i ^ 2) = 2 / 3 ∧
    (∑ p, specific profile p ^ 2) = 16 / 3 := by
  have hc (c : Fin 3) : (∑ i, profile (i, c)) / (Fintype.card Bool : ℝ) = 0 := by
    simp [profile]
  have hs (c : Fin 3) : (∑ i, profile (i, c) ^ 2) / (Fintype.card Bool : ℝ) = 1 := by
    by_cases h : c = 2 <;> norm_num [profile, Fintype.sum_bool, h]
  obtain ⟨hmean, _, _, _, _, hsplit, _⟩ := between_within_decomposition.{0, 0, 0, 0} profile hc hs
  have hbetween : 3 * (∑ i, shared profile i ^ 2) = 2 / 3 := by
    norm_num [Fintype.sum_bool, hmean, Fin.sum_univ_three, profile]
  have htotal : (∑ p, profile p ^ 2) = 6 := by
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, profile]
  rw [htotal, Fintype.card_fin, Nat.cast_ofNat, hbetween] at hsplit
  exact ⟨hbetween, by linarith⟩

-- A common shift changes the effect mean but not the two deviations from it.
example (δ : ℝ) :
    let γ : Bool → Unit → ℝ := fun c _ => (if c then 5 else 1) - δ
    meanEffect γ () = 3 - δ ∧ γ false () - meanEffect γ () = -2 ∧
      γ true () - meanEffect γ () = 2 := by
  dsimp only
  simp [meanEffect, groupMean]
  exact ⟨by ring, by ring, by ring⟩

-- With a single context even random noise has identically zero residual.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (μ : Measure Ω) (ε : Ω → I × Unit → ℝ) (i : I) :
    variance (fun ω => specific (ε ω) (i, ())) μ = 0 := by
  have hf : Finset.univ.filter (fun p : I × Unit => p.1 = i) = {(i, ())} := by
    ext ⟨j, u⟩
    cases u
    simp
  have hm (ω : Ω) : shared (ε ω) i = ε ω (i, ()) := by simp [shared, groupMean, hf]
  have hz : (fun ω => specific (ε ω) (i, ())) = 0 := by
    funext ω
    simp [specific, hm]
  rw [hz, variance_zero]

end MultiContextExpressionTest

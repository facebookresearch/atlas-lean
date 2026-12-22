/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Detection and guessing in old–new recognition memory

In the symmetric two-high-threshold model, an item is detected with probability `D ∈ [0, 1]`,
the same for studied and unstudied items; detection always gives the correct response, and
otherwise the observer answers “old” with probability `g ∈ [0, 1]`, independent of item status.
Writing `H` for the probability of answering “old” to a studied item and `F` for that of
answering “old” to a new item, the branch equations are `H = D + (1 - D) * g` and
`F = (1 - D) * g`.

## Main results

* `detection_and_guessing`: the branch equations imply `D = H - F` and, for `D < 1`,
  `g = F / (1 - D)`. At `D = 1` the rates are `(1, 0)` for every admissible guessing
  probability, so guessing is not identifiable; population rates with `H < F` cannot satisfy
  this model. The difference `H - F` is `D` by a linear combination of the branch equations,
  the guessing formula follows by cancelling `1 - D`, and `H < F` contradicts `0 ≤ D`.

## References

* H. Hill and S. Windmann, “Examining Event-Related Potential (ERP) Correlates of Decision
  Bias in Recognition Memory Judgments”, PLoS ONE 9(9) (2014), e106411, Fig. 1,
  two-high-threshold branch equations [1]–[2] and their inversion,
  https://doi.org/10.1371/journal.pone.0106411.
-/

@[expose] public section

namespace Domains.Biology.DetectionAndGuessing

/-- Detection and guessing in the symmetric two-high-threshold model of old–new recognition.
Let `D ∈ [0, 1]` and let `g, H, F : ℝ` satisfy the branch equations `H = D + (1 - D) * g` and
`F = (1 - D) * g`. These algebraic equations imply `D = H - F`, `¬ H < F`, `g = F / (1 - D)`
when `D < 1`, and at `D = 1` that `(H, F) = (1, 0)` and the same branch equations hold for every
admissible guessing probability `g' ∈ [0, 1]`, so guessing is not identifiable. When `g ∈ [0, 1]`,
`D`, `g`, `H`, and `F` carry their probabilistic interpretation as detection, guessing, hit, and
false-alarm probabilities in the symmetric two-high-threshold model.

Source: H. Hill and S. Windmann, “Examining Event-Related Potential (ERP) Correlates of Decision
Bias in Recognition Memory Judgments”, PLoS ONE 9(9) (2014), e106411, Fig. 1, two-high-threshold
branch equations [1]–[2] and their inversion, https://doi.org/10.1371/journal.pone.0106411.
The source assumes `g ∈ [0, 1]` as a conditional guessing probability; the real-valued algebraic
extension for arbitrary real `g` is derived here. -/
public theorem detection_and_guessing (D g H F : ℝ)
    (hD : D ∈ Set.Icc (0 : ℝ) 1)
    (hH : H = D + (1 - D) * g) (hF : F = (1 - D) * g) :
    D = H - F ∧
      (D < 1 → g = F / (1 - D)) ∧
      (D = 1 → H = 1 ∧ F = 0 ∧
        ∀ g' ∈ Set.Icc (0 : ℝ) 1, H = D + (1 - D) * g' ∧ F = (1 - D) * g') ∧
      ¬ H < F := by
  obtain ⟨hD0, -⟩ := hD
  have hsub : H - F = D := by linear_combination hH - hF
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro hDlt
    have hne : (1 : ℝ) - D ≠ 0 := by linarith
    rw [hF, mul_div_cancel_left₀ _ hne]
  · intro hD1
    subst hD1
    have hH1 : H = 1 := by simpa using hH
    have hF0 : F = 0 := by simpa using hF
    refine ⟨hH1, hF0, fun g' _ => ?_⟩
    simpa using ⟨hH1, hF0⟩
  · intro hlt
    linarith

end Domains.Biology.DetectionAndGuessing

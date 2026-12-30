/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.CorridorCoverTime
import Mathlib.Tactic.NormNum

/-!
# Tests for the cover time of a corridor

For $L \ge 1$, the discrete-time simple random walk on the path $0, \dots, L$ moves to a uniformly
chosen neighbor of its current state. The example with $L = 0$ is about the cover time of a path
only; no walk is defined there.

* With $L = 1$ the walk is deterministic, and the mean cover time is $1$ from both states.
* With $L = 0$ every path has cover time $0$: the only state is seen at step $0$.
* With $L = 2$, the mean cover time is $4$ from the state $0$ and $5$ from the middle.
* With $L = 4$, it is $16$ from the state $0$, $19$ from the state $1$ and $20$ from the middle,
  which is $25\%$ more than from the state $0$.
* With $L = 3$, every start gives a mean cover time between $9$ and $45/4$.

The examples have no hypothesis; the bounds for $L = 3$ hold for every start $x$.
-/

namespace MathlibExtTest.Probability.CorridorCoverTime

open MeasureTheory MathlibExt.Probability.CorridorCoverTime

/-- With $L = 1$ the mean cover time is $1$ from both states. -/
example : (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 1 le_rfl 0).toReal = 1 ∧
    (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 1 le_rfl 1).toReal = 1 := by
  refine ⟨?_, ?_⟩ <;> rw [(lintegral_coverTime _ _).2] <;> norm_num

/-- With $L = 0$ every path has cover time $0$. -/
example (ω : ℕ → Fin (0 + 1)) : coverTime ω = 0 :=
  le_antisymm (iInf₂_le 0 fun s => ⟨0, le_rfl, Fin.ext (by omega)⟩) bot_le

/-- With $L = 2$, the mean cover time from the state $0$ is $4$. -/
example : (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 2 (by norm_num) 0).toReal = 4 := by
  rw [(lintegral_coverTime _ _).2]
  norm_num

/-- With $L = 2$, the mean cover time from the middle is $5$. -/
example : (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 2 (by norm_num) 1).toReal = 5 := by
  rw [(lintegral_coverTime _ _).2]
  norm_num

/-- With $L = 4$, the mean cover time is $16$ from the state $0$, $19$ from the state $1$ and $20$
from the middle. -/
example : (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 4 (by norm_num) 0).toReal = 16 ∧
    (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 4 (by norm_num) 1).toReal = 19 ∧
    (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 4 (by norm_num) 2).toReal = 20 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [(lintegral_coverTime _ _).2] <;> norm_num

/-- With $L = 4$, the start in the middle costs $25\%$ more than the start at the state $0$. -/
example : (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 4 (by norm_num) 2).toReal =
    5 / 4 * (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 4 (by norm_num) 0).toReal := by
  rw [(lintegral_coverTime _ _).2, (lintegral_coverTime _ _).2]
  norm_num

/-- With $L = 3$, every start gives a mean cover time between $9$ and $45/4$. -/
example (x : Fin 4) :
    9 ≤ (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 3 (by norm_num) x).toReal ∧
      (∫⁻ ω, (coverTime ω : ENNReal) ∂corridorLaw 3 (by norm_num) x).toReal ≤ 45 / 4 := by
  obtain ⟨h1, h2, -⟩ := coverTime_bounds (L := 3) (by norm_num) x
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end MathlibExtTest.Probability.CorridorCoverTime

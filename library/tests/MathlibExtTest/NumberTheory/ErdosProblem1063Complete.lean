/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ErdosProblem1063Complete

/-!
# Tests for `MathlibExt.NumberTheory.ErdosProblem1063Complete`

Focused positive tests for all four public theorems (`existsException_holds`,
`smallValues_holds`, `cambieBound_holds`, `expBound_holds`), plus a sharp negative boundary test
showing that `2 ≤ k` cannot be weakened to `k = 1` in `existsException` (for `k = 1`, `n = 2`,
every `n - i` with `i < 1` DOES divide `C(2, 1) = 2`).
-/

namespace MathlibExtTest.NumberTheory.ErdosProblem1063Complete

open MathlibExt.NumberTheory.ErdosProblem1063Wanted Filter
open scoped Nat Topology

/-- Positive test for `existsException_holds` at `k = 3`, `n = 6`. -/
example : ∃ i < 3, ¬ (6 - i) ∣ (6 : ℕ).choose 3 :=
  existsException_holds (by omega) (by omega)

/-- Positive test for `smallValues_holds`: `n 2 = 4`, `n 3 = 6`, `n 4 = 9`, `n 5 = 12`. -/
example : n 2 = 4 ∧ n 3 = 6 ∧ n 4 = 9 ∧ n 5 = 12 :=
  smallValues_holds

/-- Positive test for `cambieBound_holds` at `k = 5`: `n 5 ≤ 5 * lcm(1, 2, 3, 4) = 60`. -/
example : n 5 ≤ 5 * (Finset.Icc 1 (5 - 1)).lcm id :=
  cambieBound_holds (by omega)

/-- Positive test for `expBound_holds`: extracting the `o(1)` error function `f` and bound at
`k = 5`. -/
example : ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ (n 5 : ℝ) ≤ Real.exp ((1 + f 5) * 5) := by
  obtain ⟨f, hf, hbound⟩ := expBound_holds
  exact ⟨f, hf, hbound 5⟩

/-- Negative boundary test for `existsException`: the hypothesis `2 ≤ k` is sharp — for `k = 1`
and `n = 2` (so `2 * k ≤ n` holds), there is NO exception: `2 - 0 = 2 ∣ C(2, 1) = 2`. -/
example : 2 * 1 ≤ 2 ∧ ¬ ∃ i < 1, ¬ (2 - i) ∣ (2 : ℕ).choose 1 := by
  refine ⟨by omega, ?_⟩
  rintro ⟨i, hi, hnot⟩
  have hi0 : i = 0 := by omega
  subst hi0
  exact hnot (by decide)

end MathlibExtTest.NumberTheory.ErdosProblem1063Complete

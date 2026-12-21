/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SingletonPanelCollisionReversal
import Mathlib.Tactic

open Finset

-- Count the four possible positions of the marked draw by enumerating ticket masks.
private def markedOnce (n w : ℕ) := ∑ mask ∈ range 16,
  if (∑ j ∈ range 4, if mask.testBit j then 1 else 0) = 1 then
    ∏ j ∈ range 4, (if mask.testBit j then w else n-w) else 0

-- The two ends of the continuous branch straddle twice the fixed branch width.
example : markedOnce 4641 1331 = markedOnce 4641 1000 ∧
    markedOnce 671 216 = markedOnce 671 125 ∧ markedOnce 6187 2197 = markedOnce 6187 1000 ∧
    (216-125)*4641 < 2*(1331-1000)*671 ∧ 2*(1331-1000)*6187 < (2197-1000)*4641 := by decide

-- Use the narrowed theorem with the actual observation probabilities and a direct pair sum.
private def singletonReading (p : Fin 4 → ℝ) (i : Fin 4) := 4 * p i * (1 - p i) ^ 3
private def pairAgreement (p : Fin 4 → ℝ) := ∑ i, ∑ j, if i=j then p i*p j else 0

example : ∃ p q : Fin 4 → ℝ, (∀ i, 0 < p i ∧ 0 < q i) ∧ (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
    (∀ i, singletonReading p i = singletonReading q i) ∧ pairAgreement p < pairAgreement q := by
  obtain ⟨p,q,pos,sumP,sumQ,readings,gap⟩ :=
    MathlibExt.Probability.singleton_panel_collision_reversal
  refine ⟨p,q,pos,sumP,sumQ,?_,?_⟩
  · intro i; simpa only [singletonReading,mul_assoc] using congrArg (4 * ·) (readings i)
  · simpa [pairAgreement,pow_two] using gap

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OptimisticHedgeStability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the stability of Optimistic Hedge iterates

* A run on two actions from the uniform strategy, with the losses alternating between `(1, 0)` and
  `(0, 1)` after the prediction `ℓ 0 = 0`: every ratio of consecutive iterates is at most
  `exp (6η)`.
-/

namespace MathlibExtTest.GameTheory.OptimisticHedgeStability

open MathlibExt.GameTheory.OptimisticHedgeStability Real
open MathlibExt.GameTheory.OptimisticHedge (expWeight)

-- The alternating losses, with the prediction `ℓ 0 = 0`.
private noncomputable def alt (t : ℕ) : Fin 2 → ℝ :=
  if t = 0 then 0 else if t % 2 = 1 then ![1, 0] else ![0, 1]

private noncomputable def run (η : ℝ) : ℕ → Fin 2 → ℝ
  | 0 => fun _ => 1 / 2
  | 1 => fun _ => 1 / 2
  | t + 2 => expWeight (run η (t + 1)) fun a => -η * (2 * alt (t + 1) a - alt t a)

example {η : ℝ} (hη : 0 ≤ η) {t : ℕ} (ht : 1 ≤ t) (a : Fin 2) :
    run η (t + 1) a / run η t a ≤ exp (6 * η) ∧ run η t a / run η (t + 1) a ≤ exp (6 * η) := by
  have hℓ : ∀ t a, 0 ≤ alt t a ∧ alt t a ≤ 1 := by
    intro t a
    unfold alt
    split_ifs <;> fin_cases a <;> norm_num
  have h := optimisticHedge_ratio_le hη (x := run η) (ℓ := alt) (fun _ => by norm_num [run])
    (by norm_num [run]) hℓ (fun t ht => by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simp [run]) ht a
  exact ⟨h.2.1, h.2.2.1⟩

end MathlibExtTest.GameTheory.OptimisticHedgeStability

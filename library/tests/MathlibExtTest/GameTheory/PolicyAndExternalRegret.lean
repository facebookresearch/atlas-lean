/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PolicyAndExternalRegret
import Mathlib.Tactic

/-!
# Tests for policy regret and external regret

* The losses $(1/4, 0)$ after action $0$ and $(1, 1)$ after action $1$: every sequence of $T \ge 0$
  actions has policy regret plus external regret at least $(T - 2)/4$, with equality for
  $0, \dots, 0, 1$ when $T \ge 2$; playing $0$ in every round has policy regret $0$ and external
  regret $T/4$, playing $1$ in every round has external regret $0$ and policy regret $3T/4 - 1$; the
  mean under every law on sequences is at least $(T - 2)/4$.
* The losses $(1/3, 0)$ and $(1, 2/3)$: for $T \ge 2$ every sequence has a sum between $(T - 2)/3$
  and $T/3$; for $T = 5$ the sequences $0, 0, 0, 0, 1$ and $0, 0, 0, 0, 0$ have sums $1$ and $5/3$.
* No rounds: both regrets of the empty sequence are $0$.
* Equal rows, $(\delta, \beta) = (1, 0)$: the losses do not depend on the previous action, and the
  two regrets coincide on every sequence, a case of the identity for losses that do not depend on
  past play.

Every hypothesis is proved.
-/

open Finset Convexity
open MathlibExt.GameTheory.Regret MathlibExt.GameTheory.Regret.PolicyAndExternal

namespace MathlibExtTest.GameTheory.PolicyAndExternalRegret

variable {T : ℕ}

-- The losses `(1/4, 0)` and `(1, 1)`: the sum is at least `(T - 2)/4`.
example (a : Fin T → Fin 2) :
    (T - 2) / 4 ≤ pathPolicyRegret (memoryOneLoss (1 / 4) 1) a +
      pathExternalRegret (memoryOneLoss (1 / 4) 1) a := by
  have h := sum_regrets_ge (δ := 1 / 4) (β := 1) (by norm_num) (by norm_num) (by norm_num) a
  linarith

-- The losses `(1/4, 0)` and `(1, 1)`: equality for `0, …, 0, 1`.
example (hT : 2 ≤ T) :
    pathPolicyRegret (memoryOneLoss (1 / 4) 1) (fun t : Fin T ↦ if t.val + 1 = T then 1 else 0) +
      pathExternalRegret (memoryOneLoss (1 / 4) 1)
        (fun t : Fin T ↦ if t.val + 1 = T then 1 else 0) = (T - 2) / 4 := by
  obtain ⟨h1, h2⟩ := regrets_switch_last (δ := 1 / 4) (β := 1) (by norm_num) (by norm_num) hT
  rw [h1, h2]
  ring

-- The losses `(1/4, 0)` and `(1, 1)`: constant play.
example (hT : 2 ≤ T) :
    (pathPolicyRegret (memoryOneLoss (1 / 4) 1) (fun _ : Fin T ↦ 0) = 0 ∧
      pathExternalRegret (memoryOneLoss (1 / 4) 1) (fun _ : Fin T ↦ 0) = T / 4) ∧
    (pathPolicyRegret (memoryOneLoss (1 / 4) 1) (fun _ : Fin T ↦ 1) = 3 * T / 4 - 1 ∧
      pathExternalRegret (memoryOneLoss (1 / 4) 1) (fun _ : Fin T ↦ 1) = 0) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ :=
    regrets_constant (δ := 1 / 4) (β := 1) (by norm_num) (by norm_num) le_rfl hT
  refine ⟨⟨h1, by rw [h2]; ring⟩, by rw [h3]; ring, h4⟩

-- The losses `(1/4, 0)` and `(1, 1)`: every law on sequences.
example (μ : StdSimplex ℝ (Fin T → Fin 2)) :
    (T - 2) / 4 ≤ ∑ a, μ.weights a * (pathPolicyRegret (memoryOneLoss (1 / 4) 1) a +
      pathExternalRegret (memoryOneLoss (1 / 4) 1) a) := by
  have h := expected_sum_regrets_ge (δ := 1 / 4) (β := 1) (by norm_num) (by norm_num)
    (by norm_num) μ
  linarith

-- The losses `(1/3, 0)` and `(1, 2/3)`: the sum lies between `(T - 2)/3` and `T/3`.
example (hT : 2 ≤ T) (a : Fin T → Fin 2) :
    (T - 2) / 3 ≤ pathPolicyRegret (memoryOneLoss (1 / 3) (2 / 3)) a +
        pathExternalRegret (memoryOneLoss (1 / 3) (2 / 3)) a ∧
      pathPolicyRegret (memoryOneLoss (1 / 3) (2 / 3)) a +
        pathExternalRegret (memoryOneLoss (1 / 3) (2 / 3)) a ≤ T / 3 := by
  rw [sum_regrets_third hT a]
  split_ifs <;> constructor <;> linarith

-- The losses `(1/3, 0)` and `(1, 2/3)` with `T = 5`: the sums `1` and `5/3`.
example :
    pathPolicyRegret (memoryOneLoss (1 / 3) (2 / 3)) ![0, 0, 0, 0, 1] +
        pathExternalRegret (memoryOneLoss (1 / 3) (2 / 3)) ![0, 0, 0, 0, 1] = 1 ∧
      pathPolicyRegret (memoryOneLoss (1 / 3) (2 / 3)) ![0, 0, 0, 0, 0] +
        pathExternalRegret (memoryOneLoss (1 / 3) (2 / 3)) ![0, 0, 0, 0, 0] = 5 / 3 := by
  rw [sum_regrets_third (by norm_num), sum_regrets_third (by norm_num)]
  norm_num

-- No rounds: both regrets of the empty sequence are `0`.
example (δ β : ℝ) (a : Fin 0 → Fin 2) :
    pathPolicyRegret (memoryOneLoss δ β) a = 0 ∧ pathExternalRegret (memoryOneLoss δ β) a = 0 := by
  have hc : cumulativeLoss (fun t ↦ memoryOneLoss δ β t (priorActions a t)) = fun _ ↦ 0 :=
    funext fun i ↦ by simp [cumulativeLoss]
  simp [pathPolicyRegret, pathExternalRegret, externalRegret, expectedLoss, hc]

-- Equal rows: the losses do not depend on the previous action, and the two regrets coincide.
example (a : Fin T → Fin 2) :
    pathPolicyRegret (memoryOneLoss 1 0) a = pathExternalRegret (memoryOneLoss 1 0) a := by
  have h : (memoryOneLoss 1 0 : HistoryLoss T (Fin 2)) = fun _ _ ↦ ![1, 0] := by
    funext t h i
    simp only [memoryOneLoss]
    rcases Fin.exists_fin_two.1 ⟨lastAction h, rfl⟩ with hl | hl <;> rw [hl] <;>
      fin_cases i <;> simp
  rw [h]
  exact pathPolicyRegret_oblivious (fun _ ↦ ![1, 0]) a

end MathlibExtTest.GameTheory.PolicyAndExternalRegret

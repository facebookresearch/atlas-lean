/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DeterministicNearOptimalPolicy
import Mathlib.Tactic.NormNum

/-!
# Tests for near-optimal recommendations in a deterministic system

With $\varepsilon = 0$ a policy that recommends optimal actions is optimal. In the system with one
state, the actions `true` (reward $1$) and `false` (reward $0$) and $\gamma = 1/2$, the policy that
plays `false` has return $0$, the optimal return is $2$, and its recommended action loses $1$; the
bound $\varepsilon / (1 - \gamma) = 2$ is then attained. The first example assumes rewards in
$[0, 1]$ and $0 \le \gamma < 1$; the others assume no hypothesis.
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision.DeterministicSystem

namespace CSLibExtTest.Algorithms.Lean.MDP.DeterministicNearOptimalPolicy

/-- With `ε = 0`, a policy that recommends optimal actions has the optimal return. -/
example {X A : Type*} {f : X → A → X} {r : X → A → ℝ} {γ : ℝ}
    (hr : ∀ y a, r y a ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π : X → A}
    (h : ∀ y, optimalReturn f r γ y ≤ optimalActionReturn f r γ y (π y)) (y : X) :
    optimalReturn f r γ y ≤ policyReturn f r γ π y := by
  have := optimalReturn_sub_policyReturn_le hr hγ0 hγ1 (ε := 0) (fun y => by simpa using h y) y
  simp only [zero_div, sub_nonpos] at this
  exact this

/-- One state, two actions. -/
def step : Unit → Bool → Unit := fun _ _ => ()

/-- Reward `1` for `true`, `0` for `false`. -/
def reward : Unit → Bool → ℝ := fun _ a => if a then 1 else 0

-- The return of the constant policy `b` with discount `1/2`.
private theorem policyReturn_const (b : Bool) :
    policyReturn step reward (1 / 2) (fun _ => b) () = if b then 2 else 0 := by
  cases b
  · simp [policyReturn, reward]
  · simp only [policyReturn, reward, ite_true, mul_one]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

-- The optimal return is `2`.
private theorem optimalReturn_eq : optimalReturn step reward (1 / 2) () = 2 := by
  have key : ∀ π : Unit → Bool, policyReturn step reward (1 / 2) π () ≤ 2 := by
    intro π
    rw [show π = fun _ => π () from funext fun u => by cases u; rfl, policyReturn_const]
    split_ifs <;> norm_num
  apply le_antisymm (ciSup_le key)
  have hb : BddAbove (Set.range fun π : Unit → Bool => policyReturn step reward (1 / 2) π ()) :=
    ⟨2, by rintro _ ⟨π, rfl⟩; exact key π⟩
  calc (2 : ℝ) = policyReturn step reward (1 / 2) (fun _ => true) () := by
        rw [policyReturn_const]; rfl
    _ ≤ _ := le_ciSup hb (fun _ => true)

/-- The policy `false` has return `0` and the optimal return is `2`. -/
example : policyReturn step reward (1 / 2) (fun _ => false) () = 0 ∧
    optimalReturn step reward (1 / 2) () = 2 :=
  ⟨by rw [policyReturn_const]; rfl, optimalReturn_eq⟩

/-- Its recommended action loses `1`, and the bound `ε / (1 - γ) = 2` is attained. -/
example : optimalReturn step reward (1 / 2) () - 1 =
      optimalActionReturn step reward (1 / 2) () false ∧
    optimalReturn step reward (1 / 2) () - policyReturn step reward (1 / 2) (fun _ => false) () =
      1 / (1 - 1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [optimalActionReturn, optimalReturn_eq]; simp [reward]; norm_num
  · rw [optimalReturn_eq, policyReturn_const]; norm_num

end CSLibExtTest.Algorithms.Lean.MDP.DeterministicNearOptimalPolicy

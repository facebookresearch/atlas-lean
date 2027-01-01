/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LookaheadPolicyImprovement
public meta import CSLibExt.Algorithms.Lean.MDP.LookaheadPolicyImprovement
public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation

/-!
# Tests for policy improvement by `h`-step lookahead

* Executed fixture over `ℚ`, on the maintenance MDP of the policy-iteration tests (three states,
  two actions, `γ = 9/10`). For each of the eight deterministic policies `π` and `h = 1, …, 4`:
  `V^π` by exact Gauss-Jordan elimination, `T^(h - 1) V^π` and `T^h V^π` with `bellman`, a policy
  `πh` greedy for `T^(h - 1) V^π` (checked with `policyBellman`), `V^πh`, and `V*` as the best
  of the eight policy values (checked to solve `bellman M γ V* = V*`). The check verifies
  `V^π ≤ T^(h - 1) V^π ≤ T^h V^π ≤ V^πh` and `V* - V^πh ≤ γ ^ h ‖V* - V^π‖∞` exactly; it throws
  otherwise.
* Closed checks over `ℝ`: for `h = 1` the first item gives the policy improvement theorem for
  `improve π`, and the second item is equivalent to the error bound for approximate policy
  iteration at `k = 1`, `δ = 0` (`optimalValue_sub_policyValue_approxPI_le`).
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.LookaheadPolicyImprovementTests

open Cslib.Algorithms.Lean.MarkovDecision

private abbrev St := Fin 3
private abbrev Ac := Fin 2

private meta def machine : MDP St Ac ℚ where
  reward := ![![3, 1], ![2, 0], ![-1, -4]]
  prob := ![![![1/2, 1/2, 0], ![1, 0, 0]],
    ![![0, 1/2, 1/2], ![3/4, 1/4, 0]],
    ![![0, 0, 1], ![1/2, 1/2, 0]]]

private meta def γm : ℚ := 9 / 10

/-- Solve `(I - γ P_π) V = r_π` exactly by Gauss-Jordan elimination. -/
private meta def evaluate (π : St → Ac) : St → ℚ := Id.run do
  let n := 3
  let mut a : Array (Array ℚ) := (List.finRange n).toArray.map fun i =>
    ((List.finRange n).toArray.map fun j =>
      (if i = j then 1 else 0) - γm * machine.prob i (π i) j).push (machine.reward i (π i))
  for c in [0:n] do
    let some p := (List.range' c (n - c)).find? (fun r => ((a.getD r #[]).getD c 0) != 0) | pure ()
    let tmp := a.getD c #[]
    a := (a.set! c (a.getD p #[])).set! p tmp
    let pivot := ((a.getD c #[]).getD c 0)
    a := a.set! c ((a.getD c #[]).map (· / pivot))
    for r in [0:n] do
      if r != c then
        let f := ((a.getD r #[]).getD c 0)
        a := a.set! r (((a.getD r #[]).zip (a.getD c #[])).map fun (x, y) => x - f * y)
  let col := (List.range n).map fun i => ((a.getD i #[]).getD n 0)
  return fun s => col.getD s.val 0

/-- A policy greedy for `W`: in each state, the first action with the largest action value. -/
private meta def greedyFor (W : St → ℚ) : St → Ac := fun s =>
  if qValue machine γm W s 1 > qValue machine γm W s 0 then 1 else 0

private meta def policies : List (St → Ac) :=
  (List.range 8).map fun k s => if (k / 2 ^ s.val) % 2 = 1 then 1 else 0

private meta def allLe (V W : St → ℚ) : Bool := (List.finRange 3).all fun s => V s ≤ W s

#eval do
  -- the optimal value, as the best of the eight policy values
  let Vs : St → ℚ := fun s => (policies.map fun σ => evaluate σ s).foldl max (evaluate 0 s)
  unless (List.finRange 3).all fun s => bellman machine γm Vs s = Vs s do
    throw (IO.userError "the best policy value does not solve the Bellman optimality equation")
  let mut checks := 0
  let mut strict := 0
  for π in policies do
    let Vπ := evaluate π
    let gap := (List.finRange 3).foldl (fun m s => max m |Vs s - Vπ s|) 0
    for h in [1, 2, 3, 4] do
      let W := valueIteration machine γm (h - 1) Vπ
      let πh := greedyFor W
      unless (List.finRange 3).all fun s =>
          policyBellman machine γm πh W s = bellman machine γm W s do
        throw (IO.userError s!"h = {h}: the policy is not greedy")
      let Vh := evaluate πh
      unless allLe Vπ W && allLe W (valueIteration machine γm h Vπ) &&
          allLe (valueIteration machine γm h Vπ) Vh do
        throw (IO.userError s!"h = {h}: the improvement chain fails")
      unless (List.finRange 3).all fun s => Vs s - Vh s ≤ γm ^ h * gap do
        throw (IO.userError s!"h = {h}: the loss bound fails")
      if (List.finRange 3).any fun s => valueIteration machine γm h Vπ s < Vh s then
        strict := strict + 1
      checks := checks + 1
  IO.println s!"h-step lookahead: {checks} exact checks passed; \
    T^h V^π < V^πh somewhere in {strict} of them"

/-! Closed checks over `ℝ` -/

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

-- For `h = 1`, item 1 gives the policy improvement theorem for `improve π`.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) :
    policyValue M γ hM hγ0 hγ1 π ≤ policyValue M γ hM hγ0 hγ1 (improve hM hγ0 hγ1 π) := by
  have h := (policyValue_lookahead hM hγ0 hγ1 π (improve hM hγ0 hγ1 π) le_rfl
    (by simp only [Nat.sub_self, valueIteration, Function.iterate_zero, id_eq, improve,
      policyBellman_greedy])).1
  exact h.1.trans (h.2.1.trans h.2.2)

-- For `h = 1`, item 2 gives the error bound for approximate policy iteration at `k = 1`, `δ = 0`.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : ℕ → S → A} {J : ℕ → S → ℝ}
    (hJ : ∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ 0)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ 1) s ≤
      γ ^ 1 * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0)) +
        2 * γ * 0 / (1 - γ) ^ 2 := by
  have hJ0 : J 0 = policyValue M γ hM hγ0 hγ1 (μ 0) :=
    funext fun s => sub_eq_zero.1 (abs_nonpos_iff.1 (hJ 0 s))
  have h := (policyValue_lookahead hM hγ0 hγ1 (μ 0) (μ 1) le_rfl
    (by simpa only [Nat.sub_self, valueIteration, Function.iterate_zero, id_eq, hJ0] using
      hμ 0)).2 s
  simpa using h

-- Conversely, the error bound for approximate policy iteration at `k = 1`, `δ = 0` gives item 2
-- for `h = 1`, by continuing `π, π₁` with policy iteration.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π π₁ : S → A)
    (hπ₁ : policyBellman M γ π₁ (policyValue M γ hM hγ0 hγ1 π) =
      bellman M γ (policyValue M γ hM hγ0 hγ1 π)) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π₁ s ≤
      γ ^ 1 * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) := by
  let μ : ℕ → S → A := fun k => Nat.casesOn k π fun j => (improve hM hγ0 hγ1)^[j] π₁
  have hμ : ∀ k, policyBellman M γ (μ (k + 1)) (policyValue M γ hM hγ0 hγ1 (μ k)) =
      bellman M γ (policyValue M γ hM hγ0 hγ1 (μ k)) := by
    intro k
    cases k with
    | zero => exact hπ₁
    | succ j =>
        change policyBellman M γ ((improve hM hγ0 hγ1)^[j + 1] π₁)
            (policyValue M γ hM hγ0 hγ1 ((improve hM hγ0 hγ1)^[j] π₁)) = _
        rw [Function.iterate_succ_apply', improve, policyBellman_greedy]
  have h := optimalValue_sub_policyValue_approxPI_le hM hγ0 hγ1 (μ := μ)
    (J := fun k => policyValue M γ hM hγ0 hγ1 (μ k)) (δ := 0) (by simp) hμ 1 s
  simpa [μ] using h

end Cslib.Algorithms.Lean.MarkovDecision.LookaheadPolicyImprovementTests

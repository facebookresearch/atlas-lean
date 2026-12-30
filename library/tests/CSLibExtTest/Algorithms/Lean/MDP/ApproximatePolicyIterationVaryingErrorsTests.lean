/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIterationVaryingErrors
public meta import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIterationVaryingErrors
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximate policy iteration with time-varying, one-sided evaluation errors: tests

Executed fixtures over `ℚ` on the maintenance MDP of the approximate policy iteration tests (three
states, two actions, `γ = 9/10`, optimal policy `![0, 1, 1]`). Each run performs approximate policy
iteration with an evaluation `J k = V^{μ k} + e k`, where `e k s` lies in `[-δ⁻ k, δ⁺ k]` and runs
through the two endpoints and interior points of that interval, takes `μ (k + 1)` greedy for `J k`,
evaluates every policy exactly, and checks in every state and at every step the bound
`V*(s) - V^{μ k}(s) ≤ γ ^ k ‖V* - V^{μ 0}‖∞ + γ / (1 - γ) ∑_{j < k} γ ^ (k - 1 - j) (δ⁺ j + δ⁻ j)`
(`approxPI_le_of_varying_errors`) and the one-step loss bound
`γ (δ⁺ k + δ⁻ k) / (1 - γ)` (`approxPI_step_le_of_varying_errors`); it throws otherwise.
The error sequences decay like `1/(k+1)` or geometrically, are constant and one-sided, or alternate
between overestimates and underestimates.

Closed checks over `ℝ`:
* exact policy iteration satisfies the hypotheses with `δ⁺ = δ⁻ = 0`;
* the estimate `J k = V^{μ k} + 1` satisfies them with `δ⁺ = 1` and `δ⁻ = -1`, so the error term
  vanishes;
* with `|J k - V^{μ k}| ≤ δ` for every `k`, the bound implies main's bound
  `γ ^ k ‖V* - V^{μ 0}‖∞ + 2 γ δ / (1 - γ) ^ 2` (`optimalValue_sub_policyValue_approxPI_le`);
* for estimates `J k = V^{μ k} + f / (k + 1)` with `|f| ≤ 1`, the convergence statement gives
  `‖V* - V^{μ k}‖∞ → 0`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

private abbrev St := Fin 3
private abbrev Ac := Fin 2

private meta def machine : MDP St Ac ℚ where
  reward := ![![3, 1], ![2, 0], ![-1, -4]]
  prob := ![![![1/2, 1/2, 0], ![1, 0, 0]],
    ![![0, 1/2, 1/2], ![3/4, 1/4, 0]],
    ![![0, 0, 1], ![1/2, 1/2, 0]]]

private meta def γm : ℚ := 9 / 10
private meta def sts : List St := List.finRange 3

/-- Solve `(I - γ P_π) V = r_π` exactly by Gauss-Jordan elimination. -/
private meta def evaluate (π : St → Ac) : St → ℚ := Id.run do
  let n := 3
  let mut m : Array (Array ℚ) := sts.toArray.map fun i =>
    (sts.toArray.map fun j => (if i = j then 1 else 0) - γm * machine.prob i (π i) j).push
      (machine.reward i (π i))
  for c in [0:n] do
    let some p := (List.range' c (n - c)).find? (fun r => ((m.getD r #[]).getD c 0) != 0)
      | pure ()
    let tmp := m.getD c #[]
    m := (m.set! c (m.getD p #[])).set! p tmp
    let pivot := ((m.getD c #[]).getD c 0)
    m := m.set! c ((m.getD c #[]).map (· / pivot))
    for r in [0:n] do
      if r != c then
        let f := ((m.getD r #[]).getD c 0)
        m := m.set! r (((m.getD r #[]).zip (m.getD c #[])).map fun (x, y) => x - f * y)
  let t := (List.range n).map fun i => ((m.getD i #[]).getD n 0)
  return fun s => t.getD s.val 0

/-- A greedy policy: the first action of largest value. -/
private meta def greedyQ (V : St → ℚ) : St → Ac := fun s =>
  if qValue machine γm V s 1 > qValue machine γm V s 0 then 1 else 0

private meta def supNorm (V : St → ℚ) : ℚ := sts.foldl (fun m s => max m (abs (V s))) 0

/-- The upper error bounds `δ⁺ k` of the five scenarios. -/
private meta def dpOf : ℕ → ℕ → ℚ
  | 0, k => 1 / (k + 1)
  | 1, k => 3 * (1 / 2) ^ k
  | 2, _ => 0
  | 3, _ => 1
  | _, k => if k % 2 = 0 then 5 else 0

/-- The lower error bounds `δ⁻ k` of the five scenarios. -/
private meta def dmOf : ℕ → ℕ → ℚ
  | 0, k => 1 / (k + 1)
  | 1, _ => 0
  | 2, k => 10 / (k + 1)
  | 3, _ => 3
  | _, k => if k % 2 = 0 then 0 else 5

private meta def scenarioNames : List String :=
  ["1/(k+1) on both sides", "overestimates, 3 (1/2)^k", "underestimates, 10/(k+1)",
    "constant, 1 above and 3 below", "alternating, 5 above or 5 below"]

/-- Positions in `[0, 1]` of the error `e k s` between `-δ⁻ k` and `δ⁺ k`. -/
private meta def positions : List (St → ℚ) :=
  [![1, 0, 1], ![0, 1, 1/2], ![1/3, 1, 0], ![1, 1, 1], ![0, 0, 0], ![2/3, 0, 1]]

#eval do
  let Vs := evaluate ![0, 1, 1]
  unless sts.all fun s => bellman machine γm Vs s == Vs s do
    throw (IO.userError "![0, 1, 1] is not optimal")
  let mut checks := 0
  let mut changes := 0
  for i in [0:5] do
    let name := scenarioNames.getD i ""
    let dp := dpOf i
    let dm := dmOf i
    for π0 in [(![0, 0, 0] : St → Ac), ![1, 1, 1], ![1, 0, 0], ![0, 1, 0]] do
      let V0 := evaluate π0
      let d0 := supNorm fun s => Vs s - V0 s
      let mut μ := π0
      let mut acc : ℚ := 0  -- `∑_{j < k} γ ^ (k - 1 - j) (δ⁺ j + δ⁻ j)`
      for k in [0:14] do
        let V := evaluate μ
        for s in sts do
          unless Vs s - V s ≤ γm ^ k * d0 + γm / (1 - γm) * acc do
            throw (IO.userError s!"bound fails at step {k}, scenario {name}")
          checks := checks + 1
        let t := positions.getD (k % positions.length) (fun _ => 0)
        let J : St → ℚ := fun s => V s - dm k + t s * (dp k + dm k)
        -- tabulate the new policy, so that later steps do not re-run earlier evaluations
        let tab := sts.map (greedyQ J)
        let μ' : St → Ac := fun s => tab.getD s.val 0
        let V' := evaluate μ'
        for s in sts do
          unless V s - V' s ≤ γm * (dp k + dm k) / (1 - γm) do
            throw (IO.userError s!"one-step loss bound fails at step {k}, scenario {name}")
        unless sts.all fun s => μ' s == μ s do
          changes := changes + 1
        acc := γm * acc + (dp k + dm k)
        μ := μ'
  IO.println s!"varying-error approximate policy iteration: {checks} exact checks passed, \
    {changes} policy changes"

/-! Closed checks over `ℝ` -/

section Closed

open Filter Topology Finset

variable (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-- Exact policy iteration satisfies the hypotheses with `δ⁺ = δ⁻ = 0`. -/
example (π : St → Ac) (k : ℕ) (s : St) :
    optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 k π) s ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1)
          (policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 0 π)) +
        γ / (1 - γ) * ∑ j ∈ range k, γ ^ (k - 1 - j) * ((0 : ℝ) + 0) :=
  approxPI_le_of_varying_errors hM hγ0 hγ1
    (μ := fun k => policyIteration hM hγ0 hγ1 k π)
    (J := fun k => policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 k π))
    (δp := fun _ => 0) (δm := fun _ => 0)
    (fun k s => by simp) (fun k s => by simp)
    (fun k => by
      simp only [policyIteration, Function.iterate_succ_apply']
      exact policyBellman_greedy _) k s

/-- Approximate policy iteration with the estimate `J k = V^{μ k} + 1`. -/
private noncomputable def shiftedPI (π : St → Ac) : ℕ → St → Ac
  | 0 => π
  | k + 1 => greedy M γ fun s => policyValue M γ hM hγ0 hγ1 (shiftedPI π k) s + 1

/-- A constant error has width `δ⁺ + δ⁻ = 1 + (-1) = 0`, and the bound is that of exact policy
iteration. -/
example (π : St → Ac) (k : ℕ) (s : St) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (shiftedPI M γ hM hγ0 hγ1 π k) s ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) := by
  have h := approxPI_le_of_varying_errors hM hγ0 hγ1
    (μ := shiftedPI M γ hM hγ0 hγ1 π)
    (J := fun k s => policyValue M γ hM hγ0 hγ1 (shiftedPI M γ hM hγ0 hγ1 π k) s + 1)
    (δp := fun _ => 1) (δm := fun _ => -1)
    (fun k s => by simp) (fun k s => by simp) (fun k => policyBellman_greedy _) k s
  simpa [shiftedPI] using h

/-- With `|J k - V^{μ k}| ≤ δ` for every `k`, the bound implies main's bound
`γ ^ k ‖V* - V^{μ 0}‖∞ + 2 γ δ / (1 - γ) ^ 2`. -/
example {μ : ℕ → St → Ac} {J : ℕ → St → ℝ} {δ : ℝ}
    (hJ : ∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ δ)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) (k : ℕ) (s : St) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0)) +
        2 * γ * δ / (1 - γ) ^ 2 := by
  have h := approxPI_le_of_varying_errors hM hγ0 hγ1 (δp := fun _ => δ)
    (δm := fun _ => δ) (fun k s => (abs_le.1 (hJ k s)).2)
    (fun k s => by linarith [(abs_le.1 (hJ k s)).1]) hμ k s
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hJ 0 s)
  have h1γ : 0 < 1 - γ := by linarith
  have hgeo : ∑ j ∈ range k, γ ^ (k - 1 - j) ≤ 1 / (1 - γ) := by
    rw [sum_range_reflect (fun j => γ ^ j) k, geom_sum_eq hγ1.ne k,
      show (γ ^ k - 1) / (γ - 1) = (1 - γ ^ k) / (1 - γ) by
        rw [← neg_div_neg_eq]; ring_nf]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ0 k]) h1γ.le
  have hsum : γ / (1 - γ) * ∑ j ∈ range k, γ ^ (k - 1 - j) * (δ + δ) ≤ 2 * γ * δ / (1 - γ) ^ 2 := by
    rw [← sum_mul]
    calc γ / (1 - γ) * ((∑ j ∈ range k, γ ^ (k - 1 - j)) * (δ + δ))
        ≤ γ / (1 - γ) * (1 / (1 - γ) * (δ + δ)) := by gcongr
      _ = 2 * γ * δ / (1 - γ) ^ 2 := by field_simp; ring
  linarith

/-- Approximate policy iteration with the estimate `J k = V^{μ k} + f / (k + 1)`. -/
private noncomputable def decayingPI (f : St → ℝ) (π : St → Ac) : ℕ → St → Ac
  | 0 => π
  | k + 1 => greedy M γ fun s =>
      policyValue M γ hM hγ0 hγ1 (decayingPI f π k) s + f s / ((k : ℝ) + 1)

/-- Errors bounded by `1 / (k + 1)` on both sides give convergence to the optimal value. -/
example (f : St → ℝ) (hf : ∀ s, |f s| ≤ 1) (π : St → Ac) :
    Tendsto (fun k => dist (optimalValue M γ hM hγ0 hγ1)
      (policyValue M γ hM hγ0 hγ1 (decayingPI M γ hM hγ0 hγ1 f π k))) atTop (𝓝 0) := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  refine tendsto_dist_approxPI_of_varying_errors hM hγ0 hγ1
    (J := fun k s => policyValue M γ hM hγ0 hγ1 (decayingPI M γ hM hγ0 hγ1 f π k) s +
      f s / ((k : ℝ) + 1))
    (δp := fun k => 1 / ((k : ℝ) + 1)) (δm := fun k => 1 / ((k : ℝ) + 1))
    (fun k s => ?_) (fun k s => ?_) (fun k => policyBellman_greedy _) ?_
  · simp only [add_sub_cancel_left]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hf s)) (hpos k).le
  · simp only [sub_add_cancel_left]
    rw [neg_le]
    calc -(1 / ((k : ℝ) + 1)) = -1 / ((k : ℝ) + 1) := by ring
      _ ≤ f s / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith [neg_abs_le (f s), hf s]) (hpos k).le
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end Closed

#print axioms approxPI_le_of_varying_errors
#print axioms tendsto_dist_approxPI_of_varying_errors
#print axioms approxPI_step_le_of_varying_errors

end Cslib.Algorithms.Lean.MarkovDecision

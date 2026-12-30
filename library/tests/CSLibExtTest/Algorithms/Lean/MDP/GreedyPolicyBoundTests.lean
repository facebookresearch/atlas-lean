/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GreedyPolicyBound
public meta import CSLibExt.Algorithms.Lean.MDP.GreedyPolicyBound
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Greedy policies of approximate values: tests

Executed fixtures over `ℚ` on the maintenance MDP of the value-iteration tests (`γ = 9/10`,
optimal policy `![0, 1, 1]`). For perturbations `V = V* + δ` with `|δ| ≤ d`, the run computes a
greedy policy for `V` (first action of largest value), evaluates it exactly, and checks
`0 ≤ V*(s) - V^π(s) ≤ 2 γ d / (1 - γ)` (`optimalValue_sub_policyValue_greedy_le`) and the
stopping bound with `‖V - T V‖∞` in place of `d`
(`dist_optimalValue_policyValue_le_residual_of_greedy`). Closed checks instantiate the theorems
over `ℝ`.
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

private meta def greedyQ (V : St → ℚ) : St → Ac := fun s =>
  if qValue machine γm V s 1 > qValue machine γm V s 0 then 1 else 0

#eval do
  let Vs := evaluate ![0, 1, 1]
  unless sts.all fun s => bellman machine γm Vs s == Vs s do
    throw (IO.userError "![0, 1, 1] is not optimal")
  let mut checks := 0
  for d in [(1 : ℚ) / 10, 1, 5, 20] do
    for (δ : St → ℚ) in [![d, -d, d], ![-d, d, -d], ![d, d, -d], ![0, -d, d], ![-d, 0, d / 2]] do
      let V : St → ℚ := fun s => Vs s + δ s
      let π := greedyQ V
      let Vπ := evaluate π
      let residual : ℚ := sts.foldl (fun r s => max r |V s - bellman machine γm V s|) 0
      for s in sts do
        unless 0 ≤ Vs s - Vπ s ∧ Vs s - Vπ s ≤ 2 * γm * d / (1 - γm) do
          throw (IO.userError s!"Singh-Yee bound fails for d = {d}")
        unless Vs s - Vπ s ≤ 2 * γm / (1 - γm) * residual do
          throw (IO.userError s!"stopping bound fails for residual = {residual} at state {s}")
        checks := checks + 1
  IO.println s!"greedy policies of approximate values: {checks} exact checks passed"

/-! Closed checks over `ℝ` -/

example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (V : St → ℝ) (hV : ∀ s, |V s - optimalValue M γ hM hγ0 hγ1 s| ≤ 1) (s : St) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (greedy M γ V) s ≤
      2 * γ * 1 / (1 - γ) :=
  (optimalValue_sub_policyValue_greedy_le hM hγ0 hγ1 hV s).2

-- At discount 1/2, a change of at most ε/2 certifies the selected policy is ε-optimal.
example (M : MDP St Ac ℝ) (hM : M.Stochastic) (V : St → ℝ) (ε : ℝ)
    (hV : dist V (bellman M (1 / 2) V) ≤ ε / 2) :
    dist (optimalValue M (1 / 2) hM (by norm_num) (by norm_num))
      (policyValue M (1 / 2) hM (by norm_num) (by norm_num) (greedy M (1 / 2) V)) ≤ ε := by
  refine (dist_optimalValue_policyValue_le_residual_of_greedy hM (by norm_num) (by norm_num)
    V _ (policyBellman_greedy V)).trans ?_
  norm_num
  linarith only [hV]

-- Each action jumps to its own state, but immediate rewards do not depend on the action.
private def tiedActions : MDP Ac Ac ℝ where
  reward s _ := if s = 0 then 1 else 0
  prob _ a t := if t = a then 1 else 0

private theorem tiedActions_stochastic : tiedActions.Stochastic := by
  refine ⟨fun s a t => ?_, fun s a => ?_⟩
  · simp only [tiedActions]
    split <;> norm_num
  · simp [tiedActions]

private theorem tiedActions_greedy (γ : ℝ) (π : Ac → Ac) :
    policyBellman tiedActions γ π 0 = bellman tiedActions γ 0 := by
  funext s
  have hq : qValue tiedActions γ (0 : Ac → ℝ) s = fun _ => tiedActions.reward s 0 := by
    funext a
    simp [qValue, tiedActions]
  change qValue tiedActions γ 0 s (π s) =
    Finset.univ.sup' Finset.univ_nonempty (qValue tiedActions γ 0 s)
  rw [hq, Finset.sup'_const]

-- The theorem applies even to a tie-breaking policy that disagrees with the fixed selector.
example (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ π : Ac → Ac, π ≠ greedy tiedActions γ 0 ∧
      dist (optimalValue tiedActions γ tiedActions_stochastic hγ0 hγ1)
          (policyValue tiedActions γ tiedActions_stochastic hγ0 hγ1 π) ≤
        2 * γ / (1 - γ) * dist (optimalValue tiedActions γ tiedActions_stochastic hγ0 hγ1) 0 := by
  let π : Ac → Ac := fun s => if greedy tiedActions γ 0 s = 0 then 1 else 0
  refine ⟨π, ?_, dist_optimalValue_policyValue_le_of_greedy tiedActions_stochastic hγ0 hγ1
    0 π (tiedActions_greedy γ π)⟩
  intro heq
  have h := congrFun heq 0
  change (if greedy tiedActions γ 0 0 = 0 then 1 else 0) = greedy tiedActions γ 0 0 at h
  by_cases hg : greedy tiedActions γ 0 0 = 0
  · have h10 : (1 : Ac) ≠ 0 := by decide
    rw [ite_eq_left hg, hg] at h
    exact h10 h
  · rw [ite_eq_right hg] at h
    exact hg h.symm

-- At zero discount every tied policy has exactly the optimal value.
example (π : Ac → Ac) :
    optimalValue tiedActions 0 tiedActions_stochastic (by norm_num) (by norm_num) =
      policyValue tiedActions 0 tiedActions_stochastic (by norm_num) (by norm_num) π := by
  have h := dist_optimalValue_policyValue_le_of_greedy tiedActions_stochastic (by norm_num)
    (by norm_num) 0 π (tiedActions_greedy 0 π)
  exact dist_le_zero.mp (by simpa only [mul_zero, zero_div, zero_mul] using h)

#print axioms dist_optimalValue_policyValue_le_residual_of_greedy
#print axioms dist_optimalValue_policyValue_le_of_greedy
#print axioms optimalValue_sub_policyValue_greedy_le
#print axioms optimalValue_sub_policyValue_greedy_valueIteration_le

end Cslib.Algorithms.Lean.MarkovDecision

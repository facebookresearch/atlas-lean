/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueFunctionLine
public meta import CSLibExt.Algorithms.Lean.MDP.ValueFunctionLine
public meta import CSLibExtTest.Algorithms.Lean.MDP.TwoStateSolver
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation

/-!
# Values of mixtures of two policies that differ in one state fill a segment: tests

Executed checks over `ℚ` on a two-state, two-action MDP with discount `γ = 4/5`. A stationary
stochastic policy is a table `σ x a`; its value solves the two linear equations
`V x = r^σ(x) + γ ∑ y, P^σ(x, y) V y`, computed exactly by Cramer's rule with the shared solver
`solveTwoState` (for each base policy the run first checks that its computed values satisfy these
equations). For base policies `σ₀`, states `s` and rows `q`, the policy `σ₁` that plays `q` in `s`
and `σ₀` elsewhere agrees with `σ₀` outside `s`, and the run checks exactly that for
`α ∈ {0, 1/5, 1/3, 1/2, 4/5, 1}` the mixture `(1 - α) σ₀ + α σ₁` has value
`V^{σ₀} + c(α) (V^{σ₁} - V^{σ₀})` with `c(0) = 0`, `c(1) = 1` and `c` strictly increasing along
these values whenever `V^{σ₁} ≠ V^{σ₀}`, and value `V^{σ₀}` otherwise
(`exists_stochValue_mix_eq_add_smul`, `range_stochValue_mix`).

The run throws on the first failed check; the closed checks below instantiate the theorems
over `ℝ`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open StochasticPolicy

private abbrev St := Fin 2
private abbrev Ac := Fin 2

/-- The fixture: rewards `r(x, a)` and transition probabilities `P(x, a, y)`. -/
private meta def twoState : MDP St Ac ℚ where
  reward := ![![2, -1], ![0, 3]]
  prob := ![![![3/4, 1/4], ![1/3, 2/3]], ![![1/2, 1/2], ![1/5, 4/5]]]

private meta def γq : ℚ := 4 / 5

/-- The transition matrix `P^σ(x, y)` and expected reward `r^σ(x)` of a policy table `σ`. -/
private meta def chain (σ : St → Ac → ℚ) : (St → St → ℚ) × (St → ℚ) :=
  (fun x y => σ x 0 * twoState.prob x 0 y + σ x 1 * twoState.prob x 1 y,
    fun x => σ x 0 * twoState.reward x 0 + σ x 1 * twoState.reward x 1)

/-- The policy that plays the row `q` in state `s` and `σ` elsewhere. -/
private meta def setRow (σ : St → Ac → ℚ) (s : St) (q : Ac → ℚ) : St → Ac → ℚ :=
  fun x a => if x = s then q a else σ x a

/-- The number `c` with `v = c w`, if `w ≠ 0` and there is one; `0` if `v = w = 0`. -/
private meta def ratio? (v w : St → ℚ) : Option ℚ :=
  if w 0 != 0 then (if v 1 * w 0 == v 0 * w 1 then some (v 0 / w 0) else none)
  else if w 1 != 0 then (if v 0 == 0 then some (v 1 / w 1) else none)
  else if v 0 == 0 && v 1 == 0 then some 0 else none

#eval do
  let mut checks := 0
  let bases : List (St → Ac → ℚ) :=
    [![![1, 0], ![1, 0]], ![![0, 1], ![1, 0]], fun _ _ => 1 / 2, ![![1/3, 2/3], ![3/4, 1/4]]]
  let rows : List (Ac → ℚ) := [![1, 0], ![0, 1], ![2/5, 3/5]]
  for σ₀ in bases do
    let (K₀, r₀) := chain σ₀
    let V₀ := TwoStateSolver.solveTwoState γq K₀ r₀
    -- the computed value of the base policy satisfies its Bellman equations
    for x in [(0 : St), 1] do
      unless V₀ x == r₀ x + γq * (K₀ x 0 * V₀ 0 + K₀ x 1 * V₀ 1) do
        throw (IO.userError "Cramer's rule does not solve the Bellman equations")
    for s in [(0 : St), 1] do
      for q in rows do
        let σ₁ := setRow σ₀ s q
        let (K₁, r₁) := chain σ₁
        let V₁ := TwoStateSolver.solveTwoState γq K₁ r₁
        let D : St → ℚ := fun x => V₁ x - V₀ x
        -- the mixtures
        let mut prev : Option ℚ := none
        for α in [(0 : ℚ), 1/5, 1/3, 1/2, 4/5, 1] do
          let (Kα, rα) := chain fun x a => (1 - α) * σ₀ x a + α * σ₁ x a
          let Vα := TwoStateSolver.solveTwoState γq Kα rα
          let some c := ratio? (fun x => Vα x - V₀ x) D
            | throw (IO.userError s!"mixture value off the segment line at α = {α}")
          if D 0 != 0 || D 1 != 0 then
            unless 0 ≤ c ∧ c ≤ 1 do throw (IO.userError s!"coefficient {c} outside [0, 1]")
            if α = 0 then unless c = 0 do throw (IO.userError "c(0) ≠ 0")
            if α = 1 then unless c = 1 do throw (IO.userError "c(1) ≠ 1")
            if let some p := prev then
              unless p < c do throw (IO.userError "coefficient not strictly increasing")
            prev := some c
          checks := checks + 1
  IO.println s!"values of mixtures: {checks} exact checks passed"

/-! Closed checks over `ℝ` -/

example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π₀ π₁ : StochasticPolicy St Ac) (h : ∀ x ≠ (0 : St), π₁ x = π₀ x) :
    Set.range (fun α : Set.Icc (0 : ℝ) 1 =>
        stochValue M γ hM hγ0 hγ1 (mix α α.2.1 α.2.2 π₀ π₁)) =
      segment ℝ (stochValue M γ hM hγ0 hγ1 π₀) (stochValue M γ hM hγ0 hγ1 π₁) :=
  range_stochValue_mix hM hγ0 hγ1 π₀ π₁ h

-- A mixture's value lies on the segment.
example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π₀ π₁ : StochasticPolicy St Ac) (h : ∀ x ≠ (0 : St), π₁ x = π₀ x) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    stochValue M γ hM hγ0 hγ1 (mix α hα0 hα1 π₀ π₁) ∈
      segment ℝ (stochValue M γ hM hγ0 hγ1 π₀) (stochValue M γ hM hγ0 hγ1 π₁) := by
  rw [← range_stochValue_mix hM hγ0 hγ1 π₀ π₁ h]
  exact ⟨⟨α, hα0, hα1⟩, rfl⟩

-- The coefficient function of the mixtures has the stated boundary values, and with the same
-- coefficients every mixture's value lies on the line through the two values.
example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π₀ π₁ : StochasticPolicy St Ac) (h : ∀ x ≠ (1 : St), π₁ x = π₀ x) :
    ∃ c : ℝ → ℝ, c 0 = 0 ∧ c 1 = 1 ∧ ∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
      stochValue M γ hM hγ0 hγ1 (mix α hα0 hα1 π₀ π₁) = stochValue M γ hM hγ0 hγ1 π₀ +
        c α • (stochValue M γ hM hγ0 hγ1 π₁ - stochValue M γ hM hγ0 hγ1 π₀) := by
  obtain ⟨c, h0, h1, -, -, hmix⟩ := exists_stochValue_mix_eq_add_smul hM hγ0 hγ1 π₀ π₁ h
  exact ⟨c, h0, h1, hmix⟩

#print axioms exists_stochValue_mix_eq_add_smul
#print axioms range_stochValue_mix

end Cslib.Algorithms.Lean.MarkovDecision.Simplex

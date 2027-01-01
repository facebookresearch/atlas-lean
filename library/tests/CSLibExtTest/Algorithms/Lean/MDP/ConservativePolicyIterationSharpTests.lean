/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ConservativePolicyIterationSharp
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation

/-!
# A sharper occupancy shift and conservative policy iteration bound: tests

An executed fixture over `ℚ`: a two-state, two-action MDP with `γ = 9/10`. A stochastic policy
`σ` is evaluated by solving the `2 × 2` system `(I - γ P^σ) V = r^σ` exactly (Cramer's rule), and
the discounted occupancy `d(s₀, ·)` as the rows of `(1 - γ) (I - γ P^σ)⁻¹`. For every ordered pair
of six policies, every `α ∈ {1/10, 1/2, 1}` and every start state, the run checks exactly:

* the occupancy shift bound of item 1,
  `|∑ s, (d^{π_α} - d^π)(s₀, s) f s| ≤ 2 α γ C / (1 - γ (1 - α))`, for three functions `f` with
  `C = max |f|`;
* the improvement bound of item 2, with `ε` the largest `|∑ a, π'(a | s) A^π(s, a)|`, and that its
  penalty is at most the penalty `2 α² γ ε / (1 - γ)²` of `cpi_improvement`.

It throws otherwise, and reports how many checks have the sharper bound strictly below the older
one. Closed checks over `ℝ` derive `cpi_improvement` from the new theorem and specialize item 1 to
`α = 1`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open StochasticPolicy

private abbrev St := Fin 2
private abbrev Ac := Fin 2

private meta def rw2 : St → Ac → ℚ := ![![3, 1], ![-1, 2]]

private meta def pr2 : St → Ac → St → ℚ :=
  ![![![1/2, 1/2], ![1, 0]], ![![1/4, 3/4], ![0, 1]]]

private meta def γt : ℚ := 9 / 10

private meta def sts : List St := List.finRange 2

private meta def sumS (f : St → ℚ) : ℚ := f 0 + f 1
private meta def sumA (f : Ac → ℚ) : ℚ := f 0 + f 1

/-- Solve `(I - γ K) x = b` for two states by Cramer's rule. -/
private meta def solve (K : St → St → ℚ) (b : St → ℚ) : St → ℚ :=
  let m00 := 1 - γt * K 0 0
  let m01 := -(γt * K 0 1)
  let m10 := -(γt * K 1 0)
  let m11 := 1 - γt * K 1 1
  let det := m00 * m11 - m01 * m10
  ![(b 0 * m11 - m01 * b 1) / det, (m00 * b 1 - m10 * b 0) / det]

private meta def kernel (σ : St → Ac → ℚ) (s s' : St) : ℚ := sumA fun a => σ s a * pr2 s a s'

private meta def value (σ : St → Ac → ℚ) : St → ℚ :=
  solve (kernel σ) fun s => sumA fun a => σ s a * rw2 s a

private meta def visit (σ : St → Ac → ℚ) (s₀ s : St) : ℚ :=
  (1 - γt) * solve (kernel σ) (fun s' => if s' = s then 1 else 0) s₀

private meta def adv (σ : St → Ac → ℚ) (s : St) (a : Ac) : ℚ :=
  rw2 s a + γt * sumS (fun s' => pr2 s a s' * value σ s') - value σ s

private meta def mixQ (α : ℚ) (σ ρ : St → Ac → ℚ) : St → Ac → ℚ :=
  fun s a => (1 - α) * σ s a + α * ρ s a

private meta def policies : List (St → Ac → ℚ) :=
  [![![1, 0], ![1, 0]], ![![0, 1], ![0, 1]], ![![1, 0], ![0, 1]], fun _ _ => 1 / 2,
    ![![1/3, 2/3], ![3/4, 1/4]], ![![0, 1], ![5/6, 1/6]]]

#eval do
  let mut checks := 0
  let mut strict := 0
  for (σ : St → Ac → ℚ) in policies do
    for (ρ : St → Ac → ℚ) in policies do
      let g : St → ℚ := fun s => sumA fun a => ρ s a * adv σ s a
      let ε := sts.foldl (fun m s => max m |g s|) 0
      for α in [1/10, 1/2, 1] do
        let σα := mixQ α σ ρ
        for s₀ in sts do
          for (f : St → ℚ) in [![1, -1], ![2, 5], ![-3, 0]] do
            let C := sts.foldl (fun m s => max m |f s|) 0
            let shift := |sumS fun s => (visit σα s₀ s - visit σ s₀ s) * f s|
            unless shift ≤ 2 * α * γt * C / (1 - γt * (1 - α)) do
              throw (IO.userError "occupancy shift bound fails")
            checks := checks + 1
          let 𝔸 := sumS fun s => visit σ s₀ s * g s
          let gain := value σα s₀ - value σ s₀
          let penalty := 2 * α ^ 2 * γt * ε / ((1 - γt) * (1 - γt * (1 - α)))
          unless α / (1 - γt) * 𝔸 - penalty ≤ gain do
            throw (IO.userError "sharper CPI improvement bound fails")
          unless penalty ≤ 2 * α ^ 2 * γt * ε / (1 - γt) ^ 2 do
            throw (IO.userError "sharper penalty exceeds the older one")
          if penalty < 2 * α ^ 2 * γt * ε / (1 - γt) ^ 2 then strict := strict + 1
          checks := checks + 1
  IO.println s!"sharper occupancy shift and CPI: {checks} exact checks passed, \
    {strict} strictly sharper"

/-! Closed checks over `ℝ` -/

-- `cpi_improvement` follows, since `(1 - γ)² ≤ (1 - γ) (1 - γ (1 - α))` and `ε ≥ 0`.
example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π π' : StochasticPolicy St Ac) {ε : ℝ}
    (hε : ∀ s, |∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a| ≤ ε) (s₀ : St) :
    α / (1 - γ) * ∑ s, occupancy hM hγ0 hγ1 π s₀ s *
        ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a -
      2 * α ^ 2 * γ * ε / (1 - γ) ^ 2 ≤
    stochValue M γ hM hγ0 hγ1 (mix α hα0 hα1 π π') s₀ - stochValue M γ hM hγ0 hγ1 π s₀ := by
  refine le_trans ?_ ((cpi_improvement_sharp hM hγ0 hγ1 α hα0 hα1 π π' s₀).2 ε hε)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have h1γ : 0 < 1 - γ := by linarith
  have hle : (1 - γ) ^ 2 ≤ (1 - γ) * (1 - γ * (1 - α)) := by
    nlinarith [mul_nonneg h1γ.le (mul_nonneg hγ0 hα0)]
  have hnum : 0 ≤ 2 * α ^ 2 * γ * ε := by positivity
  exact sub_le_sub_left (div_le_div_of_nonneg_left hnum (by positivity) hle) _

-- With `α = 1` the occupancy shift is at most `2 γ C`.
example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π π' : StochasticPolicy St Ac) (s₀ : St) (f : St → ℝ) (C : ℝ) (hf : ∀ s, |f s| ≤ C) :
    |∑ s, (occupancy hM hγ0 hγ1 (mix 1 zero_le_one le_rfl π π') s₀ s -
      occupancy hM hγ0 hγ1 π s₀ s) * f s| ≤ 2 * γ * C := by
  simpa using (cpi_improvement_sharp hM hγ0 hγ1 1 zero_le_one le_rfl π π' s₀).1 f C hf

#print axioms cpi_improvement_sharp

end Cslib.Algorithms.Lean.MarkovDecision.Simplex

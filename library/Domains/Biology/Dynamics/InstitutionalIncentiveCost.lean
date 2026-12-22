/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Institutional incentives in finite populations: the Fermi chain and its cost

The payoff differences of the donation and public goods games, the Fermi birth–death chain
on the number of cooperators, its fundamental matrix and the expected total cost of
institutional reward or punishment (Duong and Han, Proc. R. Soc. A 477 (2021), §2).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.InstitutionalIncentiveCost

/-- The cooperator-minus-defector payoff difference in the donation game with benefit `b` and
cost `c` in a population of `N` players: `δ = -(c + b / (N - 1))`. -/
noncomputable def donationPayoffDifference (N : ℕ) (b c : ℝ) : ℝ :=
  -(c + b / ((N : ℝ) - 1))

/-- The cooperator-minus-defector payoff difference in the public goods game with group size
`n`, multiplication factor `r` and cost `c` in a population of `N` players:
`δ = -c (1 - r (N - n) / (n (N - 1)))`. -/
noncomputable def publicGoodsPayoffDifference (N n : ℕ) (r c : ℝ) : ℝ :=
  -c * (1 - r * ((N : ℝ) - n) / ((n : ℝ) * ((N : ℝ) - 1)))

/-- A Fermi step from the state with `k = i.val + 1` cooperators: with payoff difference `δ`,
incentive `θ` and selection intensity `β`, the probability of moving to `k + 1` cooperators
(`up = true`) or to `k - 1` (`up = false`) is
`T^±(k) = k (N - k) / N² · (1 + exp (∓β (δ + θ)))⁻¹`. -/
noncomputable def fermiStep (N : ℕ) (β δ θ : ℝ) (i : Fin (N - 1))
    (up : Bool) : ℝ :=
  let k : ℝ := (i.val : ℝ) + 1
  k * ((N : ℝ) - k) / (N : ℝ) ^ 2 /
    (1 + Real.exp ((if up then -β else β) * (δ + θ)))

/-- The transient matrix `U` of the Fermi chain on the states `1, …, N - 1`, where index `i`
stands for `i.val + 1` cooperators: `U i i = 1 - T⁺(i) - T⁻(i)`, `U i (i + 1) = T⁺(i)`,
`U i (i - 1) = T⁻(i)`, and every other entry is `0`. Transitions to the absorbing states `0`
and `N` are omitted. -/
noncomputable def transientMatrix (N : ℕ) (β δ θ : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  fun i j =>
    if i = j then 1 - fermiStep N β δ θ i true - fermiStep N β δ θ i false
    else if j.val = i.val + 1 then fermiStep N β δ θ i true
    else if i.val = j.val + 1 then fermiStep N β δ θ i false
    else 0

/-- The fundamental matrix `F = (I - U)⁻¹` of the transient states, where
`U = transientMatrix N β δ θ`; Mathlib's matrix inverse is `0` when `I - U` is singular. -/
noncomputable def fundamentalMatrix (N : ℕ) (β δ θ : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (1 - transientMatrix N β δ θ)⁻¹

/-- The expected total incentive cost when the initial cooperator count is equally likely to be
`1` or `N - 1`: `E = θ ∑ᵢ (F 1 i + F (N - 1) i) / 2 · wᵢ`, summed over the transient states
`i = 1, …, N - 1` with `F = fundamentalMatrix N β δ θ`, where `wᵢ = i` for reward
(`reward = true`, paying each cooperator) and `wᵢ = N - i` for punishment (`reward = false`,
paying to punish each defector). The value for `N < 2` is an auxiliary extension by zero. -/
noncomputable def expectedCost (reward : Bool) (N : ℕ) (β δ θ : ℝ) : ℝ :=
  if hN : 2 ≤ N then
    let first : Fin (N - 1) := ⟨0, by omega⟩
    let last : Fin (N - 1) := ⟨N - 2, by omega⟩
    let F := fundamentalMatrix N β δ θ
    θ * ∑ i : Fin (N - 1), (F first i + F last i) / 2 *
      (if reward then (i.val : ℝ) + 1 else (N : ℝ) - ((i.val : ℝ) + 1))
  else 0

end Domains.Biology.Dynamics.InstitutionalIncentiveCost

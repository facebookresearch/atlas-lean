/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # The finite state and jump rates for particle–agent pairing -/

@[expose] public section

namespace Domains.Biology.Dynamics.ParticlePairing

open Finset ProbabilityTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **States of the fixed-agent pairing chain.** For particle counts `C j` by type and `A`
agents, `x j` counts the free particles of type `j`. It ranges from zero to `C j` inclusive.
The number of bound particles is `∑ j, C j - ∑ j, x j`; it cannot exceed `A`, since each
bound particle uses one agent. The all-free state is allowed even when `A = 0`.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §3, state space and Eq. (18), p. 9)][fromion2023pairing].
For fewer agents than particles the state is restricted to the physically feasible counts in
Eq. (18), where the number of free agents is nonnegative. -/
abbrev State (C : ι → ℕ) (A : ℕ) :=
  {x : (j : ι) → Fin (C j + 1) // ∑ j, C j ≤ A + ∑ j, (x j : ℕ)}

/-- **Free agents at a state of the pairing chain.** The number of free agents is the number
of agents plus the number of free particles minus the total number of particles. Subtraction
in `ℕ` agrees with the integer formula here because the state requires a nonnegative result.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §3, Eq. (18), p. 9)][fromion2023pairing]. -/
def freeAgents {C : ι → ℕ} {A : ℕ} (x : State C A) : ℕ :=
  (A + ∑ j, (x.val j : ℕ)) - ∑ j, C j

open scoped Classical in
/-- The off-diagonal jump rate from `x` to `y` in the fixed-agent pairing chain. Changes
other than increasing or decreasing a single free count by one have rate zero, including
`x = y`. A split of type `j` has rate `η j` times the bound count; pairing has rate
`pairRate j` times the free count of type `j` times the free-agent count.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §3, p. 9, jump rates before Eq. (16))][fromion2023pairing]. -/
noncomputable def jumpRate {C : ι → ℕ} {A : ℕ} (pairRate η : ι → ℝ≥0) (x y : State C A) : ℝ :=
  ∑ j, if ∀ k ≠ j, y.val k = x.val k then
    (if (y.val j : ℕ) = (x.val j : ℕ) + 1 then (η j : ℝ) * (C j - (x.val j : ℝ)) else 0) +
    (if (x.val j : ℕ) = (y.val j : ℕ) + 1 then
      (pairRate j : ℝ) * (x.val j : ℝ) * (freeAgents x : ℝ) else 0)
  else 0

/-- **Generator of the fixed-agent pairing chain.** A splitting jump increases just the `j`th
free count by one, at rate `η j` times the number of bound particles of that type. A pairing
jump decreases just that count by one, at rate `pairRate j` times the free count of its type
times the free-agent count. All other off-diagonal rates vanish; the diagonal is the negative
sum of the outgoing rates. The pairing and splitting rates are nonnegative; zero is allowed.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §3, p. 9, jump rates before Eq. (16))][fromion2023pairing]. -/
noncomputable def generator {C : ι → ℕ} {A : ℕ} (pairRate η : ι → ℝ≥0) :
    Matrix (State C A) (State C A) ℝ :=
  fun x y => jumpRate pairRate η x y - if x = y then ∑ z, jumpRate pairRate η x z else 0

/-- The fixed-agent pairing generator is a rate matrix: its off-diagonal entries are
nonnegative and its rows sum to zero.

Source: derived here from the jump rates. -/
theorem isRateMatrix_generator {C : ι → ℕ} {A : ℕ} (pairRate η : ι → ℝ≥0) :
    IsRateMatrix (generator (C := C) (A := A) pairRate η) := by
  constructor
  · intro x y hxy
    rw [generator, ite_eq_right hxy, sub_zero, jumpRate]
    apply sum_nonneg
    intro j _
    split_ifs with h huv hvu <;> try positivity
    all_goals
      have hle : (x.val j : ℕ) ≤ C j := Nat.lt_succ_iff.mp (x.val j).isLt
      have hreal : (x.val j : ℝ) ≤ C j := by exact_mod_cast hle
      positivity
  · intro x
    simp [generator, sum_sub_distrib]

/-- **Overloaded pairing drift.** At a free-particle vector `f`, splitting adds
`η j (c j - f j)` to type `j`, and pairing removes `pairRate j * f j` times
`(∑ k, η k (c k - f k)) / (∑ k, pairRate k * f k)`. The intended domain has nonnegative
coordinates `f j` with positive total mass and positive pairing rates, so the denominator there is
positive; Lean uses zero for quotients with denominator zero.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §3.1, Prop. 5, pp. 10–11)][fromion2023pairing]. The signs follow
the integral identity (23) rather than the reversed signs printed in (25). -/
noncomputable def overloadedDrift (c : ι → ℝ) (pairRate η : ι → ℝ≥0) (f : ι → ℝ) (j : ι) : ℝ :=
  (η j : ℝ) * (c j - f j) - (pairRate j : ℝ) * f j *
    ((∑ k, (η k : ℝ) * (c k - f k)) / ∑ k, (pairRate k : ℝ) * f k)

/-- **Critical pairing drift.** At a scaled free-particle vector `f`, the drift of type `j`
is `c j * η j - pairRate j * f j * ∑ k, |f k|`. On the nonnegative domain the sum is the
sum of the free-particle coordinates.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §3.2, Thm. 9, Eq. (28), p. 13)][fromion2023pairing]. -/
noncomputable def criticalDrift (c : ι → ℝ) (pairRate η : ι → ℝ≥0) (f : ι → ℝ) (j : ι) : ℝ :=
  c j * (η j : ℝ) - (pairRate j : ℝ) * f j * ∑ k, |f k|

end Domains.Biology.Dynamics.ParticlePairing

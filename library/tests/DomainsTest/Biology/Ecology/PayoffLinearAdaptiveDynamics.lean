/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PayoffLinearAdaptiveDynamics
import Mathlib.Tactic.NormNum

/-!
# Tests for payoff-linear strategies

With Axelrod's payoffs `R = 3`, `S = 0`, `T = 5`, `P = 1`:

* the extortionate strategy `(9/13, 0, 7/13, 0)` is a zero-determinant strategy with
  `α = 1/13`, `β = -3/13`, `γ = 2/13`, hence a `(1, 1/3)`-strategy;
* unconditional cooperation is a `(3, -2/3)`-strategy and unconditional defection a
  `(1, -1/4)`-strategy;
* the extortioner earns `41/11` against unconditional cooperation, which earns `21/11`.

With `R = 4`, `S = 0`, `T = 5`, `P = 3`, a prisoner's dilemma with `2R > T + S` but
`2P > T + S` (not one under the source's assumption `R > (T + S) / 2 > P`), unconditional
defection is not payoff-linear: its enforced slope would be `-3/2`.

In a population of two the baseline of slope `1/2` falls, and in a population of four it rises.

## References

* C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance",
  PLoS ONE 8 (2013), e77886, Eqs. (5), (8) and (11).
-/

open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.PayoffLinearAdaptiveDynamics
open Domains.Biology.Ecology.MemoryNAdaptiveDynamics (selectionGradient)
open Matrix Set

namespace DomainsTest.Biology.Ecology.PayoffLinearAdaptiveDynamics

private theorem extortioner_isStrategy : IsStrategy ![9 / 13, 0, 7 / 13, 0] := by
  intro i; fin_cases i <;> norm_num

private theorem extortioner_pTilde :
    pTilde ![9 / 13, 0, 7 / 13, 0] =
      fun i => 1 / 13 * payoffX 3 0 5 1 i + -3 / 13 * payoffY 3 0 5 1 i + 2 / 13 := by
  ext i; fin_cases i <;> norm_num [pTilde, payoffX, payoffY]

private theorem extortioner_isPayoffLinear :
    IsPayoffLinear 3 0 5 1 ![9 / 13, 0, 7 / 13, 0] 1 (1 / 3) := by
  have h := (isPayoffLinear_of_pTilde_eq (by norm_num) (by norm_num) extortioner_isStrategy
    extortioner_pTilde (by norm_num) (by norm_num)).1
  norm_num at h
  exact h

private theorem allC_isPayoffLinear : IsPayoffLinear 3 0 5 1 (fun _ => 1) 3 (-(2 / 3)) := by
  have h := isPayoffLinear_allC (R := 3) (S := 0) (T := 5) (P := 1) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h
  exact h

private theorem allD_isPayoffLinear : ∃ l s, IsPayoffLinear 3 0 5 1 (fun _ => 0) l s :=
  ((exists_isPayoffLinear_allD_iff (R := 3) (by norm_num) (by norm_num)).1).2 (by norm_num)

private theorem allD_baseline_slope {l s : ℝ} (h : IsPayoffLinear 3 0 5 1 (fun _ => 0) l s) :
    l = 1 ∧ s = -(1 / 4) := by
  have := (exists_isPayoffLinear_allD_iff (R := 3) (by norm_num) (by norm_num)).2 l s h
  norm_num at this
  exact this

private theorem allD_not_isPayoffLinear : ¬ ∃ l s, IsPayoffLinear 4 0 5 3 (fun _ => 0) l s := by
  rw [(exists_isPayoffLinear_allD_iff (R := 4) (by norm_num) (by norm_num)).1]
  norm_num

private theorem extortioner_against_allC {v : Fin 4 → ℝ}
    (hv : IsStationary (markovMatrix ![9 / 13, 0, 7 / 13, 0] (fun _ => 1)) v) :
    v ⬝ᵥ payoffX 3 0 5 1 = 41 / 11 ∧ v ⬝ᵥ payoffY 3 0 5 1 = 21 / 11 := by
  obtain ⟨h₁, h₂, -⟩ := payoffs_of_isPayoffLinear extortioner_isPayoffLinear allC_isPayoffLinear
    (by norm_num) hv
  rw [h₁, h₂]
  norm_num

private theorem rate_two_falls :
    ((2 - 1) * (1 / 2 : ℝ) - 1) / ((1 + 1 / 2) * 2) < 0 := by
  have h := ((adaptiveDynamics_payoffLinear_fate (R := 0) (P := 0)).2 2 (1 / 2) le_rfl
    (by norm_num)).2.2.1 rfl
  push_cast at h
  exact h

private theorem rate_four_rises :
    0 < ((4 - 1) * (1 / 2 : ℝ) - 1) / ((1 + 1 / 2) * 4) := by
  have h := ((adaptiveDynamics_payoffLinear_fate (R := 0) (P := 0)).2 4 (1 / 2) (by norm_num)
    (by norm_num)).1
  push_cast at h
  exact h.2 (by norm_num)

private theorem infinite_gradient (l : ℝ) :
    selectionGradient traitPayoff ![l, 1 / 2] = ![1 / 3, 0] := by
  have h := (adaptiveDynamics_payoffLinear (l := l) (s := 1 / 2) (by norm_num)).1.2.2
  norm_num at h
  exact h

end DomainsTest.Biology.Ecology.PayoffLinearAdaptiveDynamics

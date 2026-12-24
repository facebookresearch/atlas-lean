/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NonadaptiveGroupTesting
import Mathlib.Tactic.NormNum

/-! # Tests for nonadaptive group testing with heterogeneous priors

Two individuals and one pool containing both: lowering the first prior from `1/2` to `1/4` does
not increase the least error, and priors `(1/4, 1/2)` sit between the constant vectors at `1/4`
and `1/2`. Each hypothesis of the monotonicity statement is met.
-/

public section

namespace DomainsTest.Biology.Epidemiology.NonadaptiveGroupTesting

open Domains.Biology.Epidemiology.NonadaptiveGroupTesting
open Finset

/-- One pool containing both individuals. -/
def G : Matrix (Fin 1) (Fin 2) Bool := fun _ _ => true

/-- Lowering the first prior from `1/2` to `1/4` does not increase the least error. -/
example : optimalError G (Function.update (fun _ => 1 / 2) 0 (1 / 4)) ≤
    optimalError G (fun _ => 1 / 2) :=
  (optimalError_monotone G).1 (fun _ => 1 / 2) 0 (1 / 4) (fun _ => by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The priors `(1/4, 1/2)` meet the hypotheses of the sandwich. -/
example : optimalError G (fun _ => univ.inf' univ_nonempty ![(1 : ℝ) / 4, 1 / 2]) ≤
      optimalError G ![1 / 4, 1 / 2] ∧
    optimalError G ![1 / 4, 1 / 2] ≤
      optimalError G (fun _ => univ.sup' univ_nonempty ![(1 : ℝ) / 4, 1 / 2]) :=
  (optimalError_monotone G).2 ![1 / 4, 1 / 2] univ_nonempty fun i => by
    fin_cases i <;> norm_num

end DomainsTest.Biology.Epidemiology.NonadaptiveGroupTesting

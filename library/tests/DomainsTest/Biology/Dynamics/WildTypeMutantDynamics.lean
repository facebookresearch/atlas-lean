/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.WildTypeMutantDynamics

/-! # Tests for wild-type and mutant dynamics under mutagenesis

Concrete-instance checks of `wildType_mutant_dynamics` with clearance `1`, replication `3`,
mutation rate `1 / 4`, and `m = 2`, `n = 5` marked positions: the initial values, the three
differential equations, the three closed forms, and positivity of the wild type.
-/

namespace DomainsTest.Biology.WildTypeMutantDynamics

open WantedExt.Biology.WildTypeMutantDynamicsWanted

/-- Initial wild-type abundance on the concrete instance. -/
example : (mutagenesisTrajectory 1 3 (1 / 4) 2 5 0).1 = 1 :=
  (wildType_mutant_dynamics 1 3 (1 / 4) 2 5).1

/-- Initial mutant abundance on the concrete instance. -/
example : (mutagenesisTrajectory 1 3 (1 / 4) 2 5 0).2 = 0 :=
  (wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.1

/-- Wild-type equation on the concrete instance. -/
example (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun t => (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1)
      ((mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1 * (3 * (1 - 1 / 4) ^ (2 + 5) - 1)) t :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.1 t ht).1

/-- Mutant equation on the concrete instance. -/
example (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun t => (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).2)
      ((mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1 * 3 * (1 - 1 / 4) ^ 2 *
          (1 - (1 - 1 / 4) ^ 5) +
        (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).2 * (3 * (1 - 1 / 4) ^ 2 - 1)) t :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.1 t ht).2.1

/-- Total-virus equation on the concrete instance. -/
example (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt
      (fun t =>
        (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1 + (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).2)
      (((mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).1 + (mutagenesisTrajectory 1 3 (1 / 4) 2 5 t).2) *
        (3 * (1 - 1 / 4) ^ 2 - 1)) t :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.1 t ht).2.2

/-- Total-virus closed form on the concrete instance. -/
example (T : ℝ) (hT : 0 ≤ T) :
    (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).1 + (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).2 =
      Real.exp ((3 * (1 - 1 / 4) ^ 2 - 1) * T) :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.2 T hT).1

/-- Wild-type closed form on the concrete instance. -/
example (T : ℝ) (hT : 0 ≤ T) :
    (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).1 =
      Real.exp ((3 * (1 - 1 / 4) ^ (2 + 5) - 1) * T) :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.2 T hT).2.1

/-- Mutant closed form on the concrete instance. -/
example (T : ℝ) (hT : 0 ≤ T) :
    (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).2 =
      Real.exp ((3 * (1 - 1 / 4) ^ 2 - 1) * T) - Real.exp ((3 * (1 - 1 / 4) ^ (2 + 5) - 1) * T) :=
  ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.2 T hT).2.2

/-- The wild-type population stays positive on the concrete instance. -/
example (T : ℝ) (hT : 0 ≤ T) : 0 < (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).1 := by
  have h : (mutagenesisTrajectory 1 3 (1 / 4) 2 5 T).1 =
      Real.exp ((3 * (1 - 1 / 4) ^ (2 + 5) - 1) * T) :=
    ((wildType_mutant_dynamics 1 3 (1 / 4) 2 5).2.2.2 T hT).2.1
  rw [h]
  exact Real.exp_pos _

end DomainsTest.Biology.WildTypeMutantDynamics

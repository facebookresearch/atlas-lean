/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CyclicPatternAvoidingStacksCyclicSortingMachine321IdentityOrbitPeriod
import MathlibExt.Combinatorics.Enumerative.ConsecutiveCyclicStackCount
import MathlibExt.Combinatorics.Enumerative.CyclicSortingMachine123Iterates
import MathlibExt.Combinatorics.Enumerative.CyclicSortingMachineReductionLength
import MathlibExt.Combinatorics.Enumerative.CyclicSortingMachineSuperimpose

/-!
# Tests for eventual periodicity of the identity under the cyclic sorting machine for `321`

These examples cover all residues modulo three, both period parities, zero and positive
thresholds, later passes, and repeated periods. The final example shows why the threshold matters.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CyclicPatternAvoidingStacksCyclicSortingMachine321IdentityOrbitPeriod

open MetaMathlibExt

example : (cyclicSortingMachine [3, 2, 1])^[0] (List.range' 1 4) =
    (cyclicSortingMachine [3, 2, 1])^[3] (List.range' 1 4) :=
  cyclicSortingMachine_321_identity_orbit_period (n := 4) (m := 0) (by decide) (by decide)

example : (cyclicSortingMachine [3, 2, 1])^[1] (List.range' 1 7) =
    (cyclicSortingMachine [3, 2, 1])^[6] (List.range' 1 7) :=
  cyclicSortingMachine_321_identity_orbit_period (n := 7) (m := 1) (by decide) (by decide)

example : (cyclicSortingMachine [3, 2, 1])^[4] (List.range' 1 8) =
    (cyclicSortingMachine [3, 2, 1])^[9] (List.range' 1 8) :=
  cyclicSortingMachine_321_identity_orbit_period (n := 8) (m := 4) (by decide) (by decide)

example : (cyclicSortingMachine [3, 2, 1])^[1] (List.range' 1 9) =
    (cyclicSortingMachine [3, 2, 1])^[7] (List.range' 1 9) :=
  cyclicSortingMachine_321_identity_orbit_period (n := 9) (m := 1) (by decide) (by decide)

example : (cyclicSortingMachine [3, 2, 1])^[3] (List.range' 1 10) =
    (cyclicSortingMachine [3, 2, 1])^[10] (List.range' 1 10) :=
  cyclicSortingMachine_321_identity_orbit_period (n := 10) (m := 3) (by decide) (by decide)

example : (cyclicSortingMachine [3, 2, 1])^[2] (List.range' 1 11) =
    (cyclicSortingMachine [3, 2, 1])^[9] (List.range' 1 11) :=
  cyclicSortingMachine_321_identity_orbit_period (n := 11) (m := 2) (by decide) (by decide)

example : (cyclicSortingMachine [3, 2, 1])^[3] (List.range' 1 20) =
    (cyclicSortingMachine [3, 2, 1])^[29] (List.range' 1 20) :=
  (cyclicSortingMachine_321_identity_orbit_period (n := 20) (m := 3) (by decide) (by decide)).trans
    (cyclicSortingMachine_321_identity_orbit_period (n := 20) (m := 16) (by decide) (by decide))

example : (cyclicSortingMachine [3, 2, 1])^[0] (List.range' 1 5) ≠
    (cyclicSortingMachine [3, 2, 1])^[3] (List.range' 1 5) := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.CyclicPatternAvoidingStacksCyclicSortingMachine321IdentityOrbitPeriod

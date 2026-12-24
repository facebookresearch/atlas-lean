/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MixedInhibition
import Mathlib.Tactic.NormNum

/-!
# Tests for mixed inhibition

Evaluate all seven components and the three kinetic constants for positive rates and
concentrations, and verify the restrictions on reactions involving the inhibitor complexes.
-/

namespace DomainsTest.Biology.MixedInhibition

open WantedExt.Biology.MixedInhibitionWanted
open MathlibExt.Biology.Dynamics.MichaelisMenten (michaelisConstant substrateRate)

private def state : Species → ℝ
  | .S => 2
  | .I => 3
  | .E => 4
  | .ES => 5
  | .EI => 6
  | .ESI => 7
  | .P => 8

example :
    mixedNetwork.massActionField (mixedRates 2 3 5 7 11 13 17) state .S = -1 ∧
    mixedNetwork.massActionField (mixedRates 2 3 5 7 11 13 17) state .I = -94 ∧
    mixedNetwork.massActionField (mixedRates 2 3 5 7 11 13 17) state .E = 6 ∧
    mixedNetwork.massActionField (mixedRates 2 3 5 7 11 13 17) state .ES = -100 ∧
    mixedNetwork.massActionField (mixedRates 2 3 5 7 11 13 17) state .EI = 18 ∧
    mixedNetwork.massActionField (mixedRates 2 3 5 7 11 13 17) state .ESI = 76 ∧
    mixedNetwork.massActionField (mixedRates 2 3 5 7 11 13 17) state .P = 25 ∧
    ¬ mixedNetwork.Reacts cxEIplusS cxESI ∧
    ¬ mixedNetwork.Reacts cxESI cxEIplusS ∧
    (∀ r, mixedNetwork.src r = cxESI → mixedNetwork.prod r .P = 0) ∧
    (∀ r, mixedNetwork.src r = cxEI → mixedNetwork.prod r .P = 0) ∧
    michaelisConstant 2 3 5 = 4 ∧
    dissocEI 7 11 = 11 / 7 ∧
    dissocESI 13 17 = 17 / 13 := by
  have h := massActionField_mixedNetwork 2 3 5 7 11 13 17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) state
  norm_num [state, substrateRate, inhibitorRate, enzymeRate, esComplexRate, eiComplexRate,
    esiComplexRate] at h
  exact h

end DomainsTest.Biology.MixedInhibition

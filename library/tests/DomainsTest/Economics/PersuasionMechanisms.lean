/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.PersuasionMechanisms

/-! # Tests for persuasion mechanisms for a privately informed receiver

For any setup: the components of `persuasionMechanism` satisfy their defining equations; the
receiver gets nothing from not acting; the obedient deviation utility is the interim state-action
term minus the interim action times the type; and with no disclosure the lowest type gets the mean
state, since the mean is positive.
-/

namespace DomainsTest.Economics.PersuasionMechanisms

open MeasureTheory unitInterval
open WantedExt.Economics.PersuasionMechanismsWanted

variable (S : Setup)

-- The defining equations hold for the realization.
example : Defines S (persuasionMechanism S).1 := (persuasionMechanism S).2

example : (persuasionMechanism S).1.stateTypeLaw = S.F.prod S.G :=
  (persuasionMechanism S).2.stateTypeLaw_eq

-- Not acting gives the receiver zero utility.
example (ω r : I) : (persuasionMechanism S).1.receiverUtility ω r 0 = 0 := by
  rw [(persuasionMechanism S).2.receiverUtility_eq]
  simp

-- The obedient deviation utility, through the identity proved for every realization.
example (π : Mechanism) (r rhat : I) :
    (persuasionMechanism S).1.deviationUtility π r rhat 0 1 =
      (persuasionMechanism S).1.interimStateAction π rhat -
        (persuasionMechanism S).1.interimAction π rhat * (r : ℝ) :=
  PersuasionDefinitions.obedientDeviationUtility_eq S (persuasionMechanism S) π r rhat

-- With no disclosure, the lowest type acts and gets the mean state.
example : (persuasionMechanism S).1.noDisclosureUtility 0 = ∫ ω, (ω : ℝ) ∂S.F := by
  rw [(persuasionMechanism S).2.noDisclosureUtility_eq, (persuasionMechanism S).2.stateMean_eq]
  simp [S.meanInterior.1.le]

end DomainsTest.Economics.PersuasionMechanisms

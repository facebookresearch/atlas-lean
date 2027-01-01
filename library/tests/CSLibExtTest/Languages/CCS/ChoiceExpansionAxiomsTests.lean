/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.CCS.ChoiceExpansionAxioms

namespace CSLibExtTest.CCS.ChoiceExpansionAxioms

open Cslib.CCS (Label)
open CSLibExt.CCS (FiniteProcess)
open CSLibExt.CCS.FiniteProcess.ChoiceExpansionSchema

private abbrev Process := FiniteProcess (Label Bool)

variable (σ : ℕ → Process)

example : equation .unit σ = (.choice (σ 0) .nil, σ 0) := rfl
example : equation .comm σ = (.choice (σ 0) (σ 1), .choice (σ 1) (σ 0)) := rfl
example : equation .assoc σ =
    (.choice (.choice (σ 0) (σ 1)) (σ 2), .choice (σ 0) (.choice (σ 1) (σ 2))) := rfl
example : equation .idem σ = (.choice (σ 0) (σ 0), σ 0) := rfl

example : equation (.expansion [] []) σ =
    (.parallel .nil .nil, .choice .nil (.choice .nil .nil)) := rfl

-- A singleton is not padded with zero; two silent moves cannot synchronize.
example : equation (.expansion [.tau] [.tau]) σ =
    (.parallel (.prefix .tau (σ 0)) (.prefix .tau (σ 1)),
      .choice (.prefix .tau (.parallel (σ 0) (.prefix .tau (σ 1))))
        (.choice (.prefix .tau (.parallel (.prefix .tau (σ 0)) (σ 1))) .nil)) := by
  simp [equation, List.mapIdx_cons, Label.Complementary]

-- A unique synchronization contributes exactly one prefix.
example : equation (.expansion [.input true] [.output true]) σ =
    (.parallel (.prefix (.input true) (σ 0)) (.prefix (.output true) (σ 1)),
      .choice (.prefix (.input true) (.parallel (σ 0) (.prefix (.output true) (σ 1))))
        (.choice (.prefix (.output true) (.parallel (.prefix (.input true) (σ 0)) (σ 1)))
          (.prefix .tau (.parallel (σ 0) (σ 1))))) := by
  simp [equation, List.mapIdx_cons, Label.Complementary]

example : (equation (.expansion [.input true, .tau, .output false] []) σ).1 =
    .parallel (.choice (.prefix (.input true) (σ 0))
      (.choice (.prefix .tau (σ 2)) (.prefix (.output false) (σ 4)))) .nil := rfl

-- Keep repeated labels, order matches by the left index first and check both polarities.
example : ∃ first second,
    (equation (.expansion [.input true, .input true, .output false]
      [.output true, .output true, .input false, .output false]) σ).2 =
      .choice first (.choice second
        (.choice (.prefix .tau (.parallel (σ 0) (σ 1)))
          (.choice (.prefix .tau (.parallel (σ 0) (σ 3)))
            (.choice (.prefix .tau (.parallel (σ 2) (σ 1)))
              (.choice (.prefix .tau (.parallel (σ 2) (σ 3)))
                (.prefix .tau (.parallel (σ 4) (σ 5)))))))) := by
  simp [equation, List.mapIdx_cons, Label.Complementary]

#print axioms CSLibExt.CCS.FiniteProcess.ChoiceExpansionSchema
#print axioms CSLibExt.CCS.FiniteProcess.ChoiceExpansionSchema.equation

end CSLibExtTest.CCS.ChoiceExpansionAxioms

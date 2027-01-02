/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsSatDecPolyManyOneRedIntegralFlowHomologousArcs

/-!
# Reduction consequences

A polynomial-time transformation preserves both acceptance and rejection of SAT instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntegralFlowHomologousArcsSatDecPolyManyOneRedIntegralFlowHomologousArcs

open MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, Cslib.CookLevin.satDec x = true ↔ integralFlowHomologousArcsDec (f x) = true) ∧
    (∀ x, Cslib.CookLevin.satDec x = false ↔ integralFlowHomologousArcsDec (f x) = false) := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_integralFlowHomologousArcs
  exact ⟨f, hf, fun x => by rw [h x], fun x => by rw [h x]⟩

end CSLibExtTest.Complexity.NPComplete.IntegralFlowHomologousArcsSatDecPolyManyOneRedIntegralFlowHomologousArcs

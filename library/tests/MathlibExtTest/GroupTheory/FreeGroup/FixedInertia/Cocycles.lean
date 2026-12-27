/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Cocycles

namespace FreeGroup.FixedInertia.Tests

-- Arbitrary values on two generators, including a prescription on the second generator.
example (ρ : Representation ℝ (FreeGroup Bool) ℝ) (u v : ℝ) :
    (fun b => if b then v else u) ∈ values ρ FreeGroup.of := by
  change _ ∈ values ρ (fun t => FreeGroupBasis.ofFreeGroup Bool (Function.Embedding.refl Bool t))
  rw [values_basis]
  exact Submodule.mem_top

-- A loop followed by its reverse has zero crossed value even for a nontrivial action.
example (ρ : Representation ℝ (FreeGroup Bool) ℝ) (v : Unit → ℝ)
    (hv : v ∈ values ρ (fun _ => FreeGroup.of true * (FreeGroup.of true)⁻¹)) :
    v () = 0 := by
  obtain ⟨d, h, hd⟩ := hv
  rw [← hd, mul_inv_cancel]
  simpa using h 1 1

end FreeGroup.FixedInertia.Tests

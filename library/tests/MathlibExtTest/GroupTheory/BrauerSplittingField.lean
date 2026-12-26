/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The theorem used here is adapted from `LeanEval.RepresentationTheory.BrauerSplittingField`
(leanprover/lean-eval at 38361be884302c7edce1908c4aef8296eb2cb27e).
Copyright 2026 Lean FRO, LLC. Author: Kim Morrison.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

import MathlibExt.GroupTheory.BrauerSplittingField
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Descent of the tautological character of the fourth roots of unity

In the complexification of the descended representation there is a nonzero vector on which
every fourth root of unity acts by that root itself.
-/

open scoped TensorProduct

namespace MathlibExtTest.GroupTheory.BrauerSplittingField

private abbrev H := rootsOfUnity 4 ℂ
private abbrev K := CyclotomicField (Monoid.exponent H) ℚ

example : ∃ (φ : K →+* ℂ) (W : Type) (_ : AddCommGroup W) (_ : Module K W)
    (σ : Representation K H W), letI := φ.toAlgebra
    ∃ v : ℂ ⊗[K] W, v ≠ 0 ∧ ∀ g : H, (σ g).baseChange ℂ v = (g.1 : ℂ) • v := by
  let _ := Fintype.ofFinite H
  let χ : H →* ℂ := (Units.coeHom ℂ).comp (rootsOfUnity 4 ℂ).subtype
  let ρ : Representation ℂ H ℂ := (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp χ
  obtain ⟨φ, W, _, _, σ, f, hf⟩ :=
    MathlibExt.GroupTheory.BrauerSplittingFieldWanted.RepresentationTheory.brauer_splitting_field
      H ℂ ρ
  let _ := φ.toAlgebra
  refine ⟨φ, W, inferInstance, inferInstance, σ, f.symm 1, ?_, fun g ↦ ?_⟩
  · intro hv
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg f hv)
  · apply f.injective
    rw [hf, map_smul, f.apply_symm_apply]
    rfl

end MathlibExtTest.GroupTheory.BrauerSplittingField

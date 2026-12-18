/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.EigenvalueLiftModLambda

open MetaMathlibExt.DeligneSerre67

open CongruenceSubgroup ModularFormClass in
/-- The lift for the singleton family of the identity, with eigenvalue `1`: a nonzero form of
nebentypus `ε`. -/
example {O : Subring ℂ} [IsDiscreteValuationRing O] {N k : ℕ} [NeZero N]
    {ε : DirichletCharacter ℂ N} (f₀ : lambdaIntegral O N (k : ℤ) ε)
    (hf₀ : f₀ ∉ IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N (k : ℤ) ε))) :
    ∃ g : ModularForm (Gamma1 N) (k : ℤ), ModularForm.HasNebentypus ε g ∧ ∃ n, qCoeff g n ≠ 0 := by
  obtain ⟨O', _, -, -, -, g, hg, -, ⟨n, hn⟩, -⟩ :=
    exists_eigenform_lift_of_family {1} (by rintro S rfl L rfl; exact Commute.refl 1) f₀ hf₀
      (fun _ => 1) (by rintro L rfl; simp)
  exact ⟨g, hg, n, fun h => hn ⟨0, Ideal.zero_mem _, h.symm⟩⟩

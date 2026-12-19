/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.PrimitiveFormsTypeKEpsilon
public import MathlibExt.NumberTheory.ModularForms.PeterssonPairing

open CongruenceSubgroup ModularFormClass UpperHalfPlane CuspForm

#check @CuspForm.typeSubmodule
#check @CuspForm.levelRaise
#check @CuspForm.oldSubmodule
#check @CuspForm.MemNewSubspace
#check @CuspForm.IsNormalizedNewform

-- Both pairings can be used side by side: `CuspForm.petersson` on `Γ₀(N)` and
-- `CuspForm.peterssonGamma1` on `Γ₁(N)`.
#check @CuspForm.petersson
#check @CuspForm.peterssonGamma1

-- The zero form is not primitive: a primitive form is nonzero by definition.
example (N : ℕ) [NeZero N] (k : ℤ) (ε : DirichletCharacter ℂ N) :
    ¬ IsNormalizedNewform ε (0 : CuspForm (Gamma1 N) k) :=
  fun h => h.2.1 rfl

-- An old generator, raised from a proper level `M`, is orthogonal to every form of the new
-- subspace.
example (N : ℕ) [NeZero N] (k : ℤ) (ε : DirichletCharacter ℂ N) {M d : ℕ} (hd : d ≠ 0)
    (hMd : M * d ∣ N) (hMN : M ≠ N) (hM : M ∣ N) {εM : DirichletCharacter ℂ M}
    (hε : ε = DirichletCharacter.changeLevel hM εM) {g : CuspForm (Gamma1 M) k}
    (hg : g ∈ typeSubmodule M k εM) {f : CuspForm (Gamma1 N) k} (hf : MemNewSubspace ε f) :
    peterssonGamma1 f (levelRaise hd hMd g) = 0 :=
  hf.2 _ (Submodule.subset_span ⟨M, d, hd, hMd, hMN, hM, εM, hε, g, hg, rfl⟩)

-- Raising the level by `d = 1` from `Γ₁(N)` to `Γ₁(N)` is the identity, as `d^(k-1) g(1 · z) = g(z)`.
example (N : ℕ) (k : ℤ) (g : CuspForm (Gamma1 N) k) (τ : ℍ) :
    levelRaise one_ne_zero (by rw [mul_one]) g τ = g τ := by
  rw [levelRaise_apply, ModularForm.heckeDiagMatrix_one, one_smul]
  simp

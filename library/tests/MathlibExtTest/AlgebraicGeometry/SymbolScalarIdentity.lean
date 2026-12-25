/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolScalarIdentity

open CategoryTheory MathlibExt.AlgebraicGeometry
open CanonicalKoszulDeterminants DeterminantScalarTensorModels

-- The normalized dual sends the two unit vectors to their original pairing.
example (R : CommRingCat.{0}) (M : ModuleCat.{0} R)
    [Module.Finite R M] [Module.Projective R M] (f : Module.Dual R M) (x : M) :
    ((identityTensorSources R).dual M inferInstance inferInstance).hom
      (vector (𝟙 R) (ModuleCat.of R (Module.Dual R M)) f) (vector (𝟙 R) M x) = f x := by
  simpa using (identityTensorSources R).dual_normalized M inferInstance inferInstance 1 1 f x

-- Conjugation by identity scalar extension compares arbitrary normalized assemblies.
set_option linter.concreteInstances false in
example [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
    {R : CommRingCat.{0}} (I : GlobalBoundedDeterminantModels.DeterminantSources)
    {m : ℕ} {Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R}
    (M : TotalTermModel R Q) (L L' : LocalizedAssembly I (𝟙 R) Q M.complex M.assembly) :
    ∃ e : (I.scalar (𝟙 R) M.complex).target.cochain ≅ (I.scalar (𝟙 R) M.complex).target.cochain,
      ∀ i, LinearMap.det (e.hom.f i ≫ (L'.termIso i).hom ≫ (L.termIso i).inv).hom = 1 := by
  exact ⟨_, localized_det_one I L L' (Iso.refl _) (fun i ↦ by simp)⟩

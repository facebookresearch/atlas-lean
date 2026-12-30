/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SymbolFilteredComparison
public import MathlibExt.AlgebraicGeometry.SymbolFieldEvaluation
public import MathlibExt.AlgebraicGeometry.SymbolSectionDetection

/-!
# Independence of Deligne symbols

At a field point the normalized filtered triangles give a cochain
isomorphism of determinant one term by term. Its action identifies
the two canonical evaluations. The top sections then agree by local
triviality on the integral target.
-/

-- These fixed universe-zero hypotheses are part of the symbol sources.
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.DeligneSymbolModels

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneSymbolModels
open MathlibExt.AlgebraicGeometry.GlobalBoundedDeterminantModels
open MathlibExt.AlgebraicGeometry.RelativeDeterminantPairings

variable [MathlibExt.AlgebraicGeometry.FourierMukai.HasDerivedPullbacks.{0}]
  [MathlibExt.AlgebraicGeometry.FourierMukai.HasDerivedPushforwards.{0}]
  [MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  [∀ R : CommRingCat.{0},
    MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.ProjectiveSources R]

/-- The source construction is independent of adapted bases, localizations
and coherent affine cochain presentations on the SAME original Deligne line. -/
public theorem symbols_independent {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ)
    (scope : RelativeScope f n) (L : Fin (n + 1) → X.Modules)
    (I : DeterminantSources)
    (P : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ Y), Presentations f L R a)
    (D : DeligneLine I f n L P) (s : RegularTuple f n L)
    (S T : SymbolSources I f n L P D s) : S.sectionValue = T.sectionValue := by
  have := scope.targetIntegral
  apply MathlibExt.AlgebraicGeometry.GenericSectionMaps.localPullbackSection_ext_field D.isLine
  intro K _ a
  let R := CommRingCat.of K
  obtain ⟨e, he⟩ := (S.total R a).filtered.comparison_det_one (T.total R a).filtered
  have hv := (S.canonical R a).value_eq_of_det_one (T.canonical R a) (S.total R a).acyclic e he
  have h := (S.affineNormalized R a).trans
    ((congrArg (tilde.isoTop (R := R) (localPairing (P R a))).hom hv).trans
      (T.affineNormalized R a).symm)
  have hleft : Function.LeftInverse ((D.affine R a).inv.app ⊤) ((D.affine R a).hom.app ⊤) :=
    fun x ↦ congrArg (fun k ↦ k.app ⊤ x) (D.affine R a).hom_inv_id
  exact hleft.injective h

end WantedExt.AlgebraicGeometry.DeligneSymbolModels

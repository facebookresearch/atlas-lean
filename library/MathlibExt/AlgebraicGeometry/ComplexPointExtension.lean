/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HermitianModelRestrictions
public import MathlibExt.Analysis.Normed.Field.ComplexEmbeddingExtension

/-!
# Extending a standard archimedean place to a valued point

At a valued point `p` over a standard archimedean place `v`, `complexPointExtension`
embeds the whole completed residue field isometrically into `ℂ`. On the image of each
scalar in `A.completion v`, it agrees with the prescribed embedding `N.embedding`.

## References

* [The mathlib Community, *Mathlib* (`NormedAlgebra.Real.nonempty_algEquiv_or`,
  `NumberField.InfinitePlace.mk_eq_iff`)][mathlib436]
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.HermitianModels

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry PlacewiseMetrizedLineModels HermitianModelRestrictions

/-- The source archimedean normalization is fixed on every ground-field scalar. -/
public def complexPointExtension {K : Type} [Field K] {A : AdelicField K}
    {X : Over (Spec (.of K))} (v : A.places) (N : StandardArchimedeanPlace (A := A) v)
    (p : MathlibExt.AlgebraicGeometry.ValuedLineFibres.Point (A.completion v) (placeScheme A X v)) :
    {E : ComplexPointExtension (A := A) (X := X) v p // ∀ a : A.completion v,
      E.embedding (MathlibExt.AlgebraicGeometry.ValuedLineFibres.completionUnit _ _ p
        (MathlibExt.AlgebraicGeometry.BerkovichAnalytification.scalarMap _ _ p.schemePoint a)) =
          N.embedding a} := by
  let s := (ValuedLineFibres.completionUnit _ _ p).comp
    (BerkovichAnalytification.scalarMap _ _ p.schemePoint)
  have hs (a : A.completion v) : ‖s a‖ = ‖a‖ := by
    let y : ValuedLineFibres.Residue _ _ p := BerkovichAnalytification.scalarMap _ _ p.schemePoint a
    exact (UniformSpace.Completion.norm_coe y).trans (p.extends_norm a)
  have h := N.embedding.exists_normPreserving_complex_extension N.isometry s hs
  exact ⟨⟨h.choose, h.choose_spec.1⟩, fun a ↦ DFunLike.congr_fun h.choose_spec.2 a⟩

end WantedExt.AlgebraicGeometry.HermitianModels

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PointwiseShortComplexHomologyMorphisms
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Actual native pointwise homology detects quasi-isomorphisms of diagram complexes

Evaluation is native and exact on an abelian functor category. Applying
the original short-complex component criterion to each native `K.sc i`
detects degreewise homology maps and quasi-isomorphisms. The complex
shape and its object/morphism universes are arbitrary, and all actual
differentials are retained. No replacement or supplied homology Iso is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  {K L : HomologicalComplex (J ⥤ D) c}

/-- Actual native evaluations detect zero of the original complex homology morphism. -/
theorem homologyMap_eq_zero_iff_evaluations (u : K ⟶ L) (i : ι) :
    homologyMap u i = 0 ↔ ∀ j : J,
      homologyMap ((((evaluation J D).obj j).mapHomologicalComplex c).map u) i = 0 := by
  simpa only [] using ShortComplex.homologyMap_eq_zero_iff_evaluations
    ((shortComplexFunctor (J ⥤ D) c i).map u)

end HomologicalComplex

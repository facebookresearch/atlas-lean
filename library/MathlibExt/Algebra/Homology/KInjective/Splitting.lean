/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingHomologyImage
public import MathlibExt.Algebra.Homology.KInjective.HomotopyModels

/-!
# Split unbounded cochain complexes with injective homology

The actual image of the normalized splitting projector is a
zero-differential native homotopy model. Injectivity of the original
homology objects gives K-injectivity of the original cochain complex
through this constructed equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Native splitting and injective original homology suffice without a degree bound. -/
theorem isKInjective_of_splitting (K : CochainComplex C ℤ) (s : Splitting K)
    [∀ i, Injective (K.homology i)] : K.IsKInjective :=
  isKInjective_of_homotopy_equiv_zero_differential
    s.homologyImageEquiv (s.homologyImageModel_d)

end CochainComplex

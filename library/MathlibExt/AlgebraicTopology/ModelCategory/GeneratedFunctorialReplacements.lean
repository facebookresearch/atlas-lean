/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGeneratedFactorization
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData

/-!
# Replacement data from cofibrant generation

The chosen factorization functors at the supplied generating families,
cardinal and ordinal bottom specialize the generic replacement constructors.
Cofibrant and fibrant replacement records remain independent.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe w uC vC

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]

/-- Cofibrant replacement from the chosen generating-cofibration factorization. -/
def CofibrantReplacementData.fromGeneration (d : CofibrantGenerationData C κ) :
    CofibrantReplacementData (C := C) :=
  CofibrantReplacementData.ofFunctorialFactorization d.cofibrantFactorizationData

/-- Fibrant replacement from the chosen generating-trivial-cofibration factorization. -/
def FibrantReplacementData.fromGeneration (d : CofibrantGenerationData C κ) :
    FibrantReplacementData (C := C) :=
  FibrantReplacementData.ofFunctorialFactorization d.fibrantFactorizationData

end HomotopicalAlgebra

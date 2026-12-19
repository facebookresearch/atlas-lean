/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialCoefficientClass
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Scalar restriction and row-layer homology classes

Restriction of scalars preserves the outgoing kernel of a module row by the
native limit-preservation instance. Its coefficient cycle-class map is therefore
epi, even when the ring homomorphism is noninjective. Naturality uses the actual
mapped row-layer homology transport.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

variable {R S : Type} [Ring R] [Ring S] (σ : R →+* S)
variable (Q : ChainComplex (ChainComplex (ModuleCat.{0} S) ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex (coefficientRowObject
  (ModuleCat.restrictScalars.{0} σ) Q) k).HasTotal (ComplexShape.down ℤ)]

/-- Restriction of scalars sends original row cycles onto the homology of the restricted layer.

The coefficient class map is epi for every \(\sigma:R\to S\). Native
kernel preservation is used; injectivity, flatness, or invertibility of
\(\sigma\) is not a hypothesis. -/
theorem rowLayerRestrictionClass_epi (p : ℤ) :
    Epi (rowLayerCoefficientClassMap (ModuleCat.restrictScalars.{0} σ) Q k p) := by
  apply rowLayerCoefficientClassMap_epi

end ChainComplex

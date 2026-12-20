/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalICellApproximation

/-!
# Clients of the original I-cell arrow approximation

A commuting square between two arbitrary arrows is transported by the actual
chosen factories. Its comparison commutes at both endpoints, and both endpoint
projections are trivial fibrations. Cofibrancy follows from the same I-cell
inclusion, without supplying an approximate arrow as an input.
-/

@[expose] public section
noncomputable section

universe w u v
open CategoryTheory Limits
open HomotopicalAlgebra HomotopicalAlgebra.OriginalICellApproximation

namespace OriginalICellApproximationClients

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B')
  (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b)

/-- The supplied commuting square, with its original endpoints fixed. -/
def square : Arrow.mk f ⟶ Arrow.mk g := Arrow.homMk a b h

/-- Applying the chosen factory to a genuine square preserves its source map. -/
example : ((cellApproximation d).map (square f g a b h)).left =
    (CofibrantReplacementData.fromGeneration d).Q.map a :=
  cellApproximation_map_left d (square f g a b h)

/-- The complete comparison is natural for the same original square. -/
example : (cellApproximation d).map (square f g a b h) ≫
      (toOriginal d).app (Arrow.mk g) =
    (toOriginal d).app (Arrow.mk f) ≫ square f g a b h :=
  (toOriginal d).naturality (square f g a b h)

/-- Both comparison components for an arbitrary arrow are trivial fibrations. -/
example : trivialFibrations C ((toOriginal d).app (Arrow.mk f)).left ∧
    trivialFibrations C ((toOriginal d).app (Arrow.mk f)).right :=
  ⟨toOriginal_left_trivialFibration d (Arrow.mk f),
    toOriginal_right_trivialFibration d (Arrow.mk f)⟩

/-- The target is cofibrant because it is built by the original I-cell factory. -/
example : IsCofibrant ((cellApproximation d).obj (Arrow.mk f)).right :=
  cellApproximation_target_cofibrant d (Arrow.mk f)

/-- The original fixed ordinal cell history is available to downstream proofs. -/
example : RelativeCellComplex.{w} (fun _ : κ.ord.ToType => d.I.homFamily)
    ((cellApproximation d).obj (Arrow.mk f)).hom :=
  cellComplex d (Arrow.mk f)

end OriginalICellApproximationClients

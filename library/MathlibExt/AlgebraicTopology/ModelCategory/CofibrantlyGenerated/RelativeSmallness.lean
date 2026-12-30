/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
-- Source: https://github.com/facebookresearch/atlas-lean/blob/cf9dc0e690eabebfa763b01cf3492e08ef822c88/MathlibExt/AlgebraicTopology/ModelCategory/CofibrantlyGenerated/RelativeSmallness.lean
module

public import MathlibExt.CategoryTheory.SmallObject.UniformRelativeGeneration
public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Cofibrant generation from uniform relative source smallness

A common small-object cardinal for the generating cofibrations and trivial cofibrations yields
cofibrant-generation data for the same two families. No local presentability is needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe w u v
open CategoryTheory Limits MorphismProperty Cardinal
open CategoryTheory.SmallObject

namespace HomotopicalAlgebra

variable {M : Type u} [Category.{v} M] [ModelCategory M]

/-- Small morphism properties `I` and `J` with uniform relative source smallness give
`CofibrantGenerationData M κ` for a common regular cardinal `κ` when
`I.rlp = trivialFibrations M` and `J.rlp = fibrations M`. In addition to the model
category structure, this uses local smallness and coproducts of the working size.
Iterations of shape `κ.ord.ToType` for every regular `κ` need not be assumed: finite
colimits and coproducts of the working size give all colimits of that size, hence these
iterations. The resulting data store the original `I` and `J`. -/
theorem exists_cofibrantGenerationData_of_uniform_relative_smallness
    (I J : MorphismProperty M) [I.IsSmall.{w}] [J.IsSmall.{w}]
    [LocallySmall.{w} M] [HasCoproducts.{w} M]
    (hI : UniformRelativeSourceSmallness.{w} I)
    (hJ : UniformRelativeSourceSmallness.{w} J)
    (hIrlp : I.rlp = trivialFibrations M) (hJrlp : J.rlp = fibrations M) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (_ : OrderBot κ.ord.ToType),
      ∃ d : CofibrantGenerationData M κ, d.I = I ∧ d.J = J := by
  have : HasColimitsOfSize.{w, w} M := has_colimits_of_hasCoequalizers_and_coproducts
  obtain ⟨κ, hκ, hb, hIκ, hJκ⟩ :=
    exists_common_relative_generation_cardinal I J hI hJ (fun _ _ => inferInstance)
  let _ : Fact κ.IsRegular := hκ
  let _ : OrderBot κ.ord.ToType := hb
  exact ⟨κ, hκ, hb,
    { I := I, J := J, I_smallObject := hIκ, J_smallObject := hJκ,
      I_rlp := hIrlp, J_rlp := hJrlp }, rfl, rfl⟩

end HomotopicalAlgebra

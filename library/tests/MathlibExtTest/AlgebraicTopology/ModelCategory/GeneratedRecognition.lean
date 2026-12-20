/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedRecognition

/-! Consumers of the two-family model-category recognition criterion. -/

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] (I J W : MorphismProperty C)
  [I.HasSmallObjectArgument.{w}] [J.HasSmallObjectArgument.{w}]
  (hW : W.HasTwoOutOfThreeProperty) (hF : I.rlp = J.rlp ⊓ W)
  (hJ : J.rlp.llp ≤ W)

example : (GeneratedRecognition.ofGenerators I J W hW hF hJ).J = J := rfl

example : (GeneratedRecognition.ofGenerators I J W hW hF hJ).givenI =
    functorialFactorizationData I.rlp.llp I.rlp := rfl

example : (GeneratedRecognition.ofGenerators I J W hW hF hJ).givenK =
    functorialFactorizationData J.rlp.llp J.rlp := rfl

example : J.rlp.llp = I.rlp.llp ⊓ W :=
  (GeneratedRecognition.ofGenerators I J W hW hF hJ).trivialCofibrations_eq

example : J.rlp = (I.rlp.llp ⊓ W).rlp :=
  (GeneratedRecognition.ofGenerators I J W hW hF hJ).fibrations_eq

example : MorphismProperty.IsWeakFactorizationSystem I.rlp.llp I.rlp :=
  (GeneratedRecognition.ofGenerators I J W hW hF hJ).cofibration_wfs

example : MorphismProperty.IsWeakFactorizationSystem J.rlp.llp J.rlp :=
  (GeneratedRecognition.ofGenerators I J W hW hF hJ).trivialCofibration_wfs

example [CategoryWithCofibrations C] [CategoryWithFibrations C]
    [CategoryWithWeakEquivalences C] [HasFiniteLimits C] [HasFiniteColimits C]
    (hCof : cofibrations C = I.rlp.llp) (hFib : fibrations C = J.rlp)
    (hWeak : weakEquivalences C = W) : ModelCategory C :=
  GeneratedRecognition.modelCategoryOnClasses
    (GeneratedRecognition.ofGenerators I J W hW hF hJ)
    hW hCof hFib hWeak

end

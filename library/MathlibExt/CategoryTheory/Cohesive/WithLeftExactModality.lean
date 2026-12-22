/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Cohesive.Basic
public import MathlibExt.CategoryTheory.Monad.LeftExactModality

/-!
# Cohesive structures with a chosen left-exact modality

The data are a `CohesiveStructure C D` and a chosen `LeftExactModality C`.
No equation between the chosen modality and the cohesive functors is required.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u'

/-- A cohesive adjoint string together with a chosen left-exact modality on `C`.
The modality has its own functor and unit; no compatibility with the adjoint string is assumed. -/
class CohesiveWithLeftExactModality
    (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
    extends CohesiveStructure C D where
  /-- The chosen left-exact modality on `C`. -/
  modality : LeftExactModality C

end CategoryTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerData
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerDimension

/-!
# The dimension axiom for integer-graded singular homology
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicTopology

universe w v u

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

noncomputable instance singularHomologyIntData_satisfiesDimensionAxiom
    (R : C) :
    (singularHomologyIntData C R).SatisfiesDimensionAxiom where
  isZero_point := isZero_singularHomologyInt_punit C R

end AlgebraicTopology

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.DerivedStackFibreModels

/-!
# Wanted stack laws for the native path pullback

Fix a commutative ring `k`, an algebra replacement functor `Q` over `k`, and a cospan
`F ⟶ H ⟵ G` of derived stacks for `Q`. Given a natural path model of `H`, the remaining
request asks for the stack laws of the fixed path pullback of this cospan.

Reference: Toën--Vezzosi, HAG II, Part 2; PTVV conventions.
-/

open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedStackFibreModels

universe u

/-- Establish the stack laws of the fixed native path pullback. -/
def_wanted derived_stack_homotopy_pullback (k : Type u) [CommRing k]
    (Q : AlgebraReplacementFunctor k) (F G H : DerivedStack Q)
    (P : NaturalPathModel H) (f : StackMap F H) (g : StackMap G H) : FibreStackModel P f g

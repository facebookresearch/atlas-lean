/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IrreducibleComponentsAlgebraicBaseChange

/-!
# Tests for irreducible components under algebraic base field extensions
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.IrreducibleComponentsAlgebraicBaseChange

open _root_.AlgebraicGeometry CategoryTheory Limits

/-- The image of an irreducible component of `X_K` is irreducible. -/
example {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k))
    {T : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (hT : T ∈ irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    IsIrreducible (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) '' T) :=
  (image_fst_mem_irreducibleComponents_of_isAlgebraic f hT).1

end MathlibExtTest.AlgebraicGeometry.IrreducibleComponentsAlgebraicBaseChange

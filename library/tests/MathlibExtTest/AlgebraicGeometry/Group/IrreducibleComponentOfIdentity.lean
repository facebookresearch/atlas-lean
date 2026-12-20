/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Group.IrreducibleComponentOfIdentity

/-!
# Tests for the irreducible component through the identity of a group scheme over a field
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.Group.IrreducibleComponentOfIdentity

open _root_.AlgebraicGeometry CategoryTheory MonObj

/-- Every local ring of a group scheme over a field has a unique minimal prime. -/
example {k : Type} [Field k] {G : Scheme.{0}} (f : G ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk f)] (g : G) : ∃! p, p ∈ minimalPrimes (G.presheaf.stalk g) :=
  (existsUnique_minimalPrimes_stalk_and_irreducibleComponent_unit f).1 g

end MathlibExtTest.AlgebraicGeometry.Group.IrreducibleComponentOfIdentity

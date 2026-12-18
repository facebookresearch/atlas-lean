/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Group.IrreducibleQuasiCompact

/-!
# Tests for irreducible group schemes
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.Group.IrreducibleQuasiCompact

open _root_.AlgebraicGeometry CategoryTheory

/-- An irreducible group scheme over `ℚ` is quasi-compact. -/
example {G : Scheme.{0}} (f : G ⟶ Spec (.of ℚ)) [GrpObj (Over.mk f)] [IrreducibleSpace G] :
    CompactSpace G :=
  compactSpace_of_irreducibleSpace_of_grpObj f

end MathlibExtTest.AlgebraicGeometry.Group.IrreducibleQuasiCompact

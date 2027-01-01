/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AlgebraicGeometry_GeometricallyIrreducible_of_irreducibleSpace_of_isAlgClosed.lean`
and
`P2M/Sol/S_AlgebraicGeometry_GeometricallyIrreducible_of_irreducibleSpace_of_isAlgClosed.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Tactic.Algebraize
public import MathlibExt.Algebra.TensorProduct.Domain

/-!
# Geometrically irreducible schemes over an algebraically closed field

An irreducible scheme over an algebraically closed field is geometrically
irreducible: every base change to a field extension stays irreducible. The
key algebraic input is that the tensor product of two field extensions of an
algebraically closed field is a domain.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry

/-- An irreducible scheme over an algebraically closed field is geometrically
irreducible. -/
theorem GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed {k : Type u} [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IrreducibleSpace X] :
    GeometricallyIrreducible f := by
  refine ⟨(geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
    (P := fun Y : Scheme.{u} => IrreducibleSpace Y)).mpr fun K _ _ => ?_⟩
  have : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    refine ⟨(geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
      (P := fun Y : Scheme.{u} => IrreducibleSpace Y)).mpr fun L _ _ => ?_⟩
    have : IsDomain (K ⊗[k] L) := Algebra.TensorProduct.isDomain_of_isAlgClosed_of_field K L
    exact (pullbackSpecIso k K L).hom.homeomorph.irreducibleSpace_iff.mpr inferInstance
  infer_instance

end AlgebraicGeometry

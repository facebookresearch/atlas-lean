/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_Module_Invertible_of_projective_of_forall_finrank_eq_one.lean`
and
`P2M/Sol/S_Module_Invertible_of_projective_of_forall_finrank_eq_one.lean`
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

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.LocalProperties.Invertible

/-! Over commutative rings, finite projective modules with rank-one field fibers are invertible. -/

@[expose] public section

universe u v

namespace Module

/-- A finite projective module whose base change to every field has rank
one is invertible.

This is the standard criterion for a module to define a line bundle: it
is used to show that projective modules of constant rank one are
invertible, to construct Picard group elements, and to recognize
invertible sheaves from their fibers. -/
theorem Invertible.of_projective_of_forall_finrank_eq_one {A : Type u} [CommRing A]
    (P : Type v) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P]
    (h : ∀ (K : Type u) [Field K] [Algebra A K],
      Module.finrank K (TensorProduct A K P) = 1) :
    Module.Invertible A P :=
  Invertible.of_localized_maximal fun m _ ↦
    have : Module.Free (Localization.AtPrime m) (LocalizedModule.AtPrime m P) :=
      free_of_flat_of_isLocalRing
    .congr (nonempty_linearEquiv_of_finrank_eq_one
      ((m.finrank_fiber_eq_rankAtStalk (M := P)).symm.trans (h m.ResidueField))).some

end Module

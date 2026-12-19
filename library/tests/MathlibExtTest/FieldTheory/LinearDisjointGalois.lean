/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.FieldTheory.LinearDisjointGalois
import Mathlib.FieldTheory.IsSepClosed

/-!
# Tests for linear disjointness from a Galois extension that need not be finite

A finite extension meeting the separable closure inside an algebraic closure only in the base is
linearly disjoint from it, and linear disjointness gives the finite rank of the compositum.
-/

open IntermediateField

/-- A finite intermediate field of `K̄ / K` meeting the separable closure only in `K` is linearly
disjoint from it. -/
example {K : Type*} [Field K] {B : IntermediateField K (AlgebraicClosure K)}
    [FiniteDimensional K B] (h : separableClosure K (AlgebraicClosure K) ⊓ B = ⊥) :
    (separableClosure K (AlgebraicClosure K)).LinearDisjoint B :=
  LinearDisjoint.of_inf_eq_bot_of_isGalois h

/-- With `A` finite as well, the theorem gives `[A ⊔ B : F] = [A : F] [B : F]`. -/
example {F E : Type*} [Field F] [Field E] [Algebra F E] {A B : IntermediateField F E}
    [IsGalois F A] [FiniteDimensional F A] [FiniteDimensional F B] (h : A ⊓ B = ⊥) :
    Module.finrank F (A ⊔ B : IntermediateField F E) =
      Module.finrank F A * Module.finrank F B :=
  (LinearDisjoint.of_inf_eq_bot_of_isGalois h).finrank_sup

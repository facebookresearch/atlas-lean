/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.SplittingField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Tests for splitting fields of a group

* Every field is a splitting field for the trivial group.
-/

open Representation

universe uK u v

-- With a trivial action the invariant subspaces are all subspaces.
private theorem isIrreducible_iff {k G V : Type*} [Field k] [Group G] [Subsingleton G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    IsIrreducible ρ ↔ IsSimpleModule k V := by
  rw [isSimpleModule_iff]
  refine OrderIso.isSimpleOrder_iff
    { toFun := Subrepresentation.toSubmodule
      invFun := fun W => ⟨W, fun g w hw => by rwa [Subsingleton.elim g 1, map_one]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

example (k : Type u) (G : Type v) [Field k] [Group G] [Subsingleton G] :
    IsSplittingField.{uK} k G := fun V _ _ ρ hρ =>
  ⟨fun K _ _ => by
    rw [← irreducible_iff_isSimpleModule_asModule, isIrreducible_iff,
      isSimpleModule_iff_finrank_eq_one] at hρ
    rw [isIrreducible_iff, isSimpleModule_iff_finrank_eq_one, Module.finrank_baseChange, hρ]⟩

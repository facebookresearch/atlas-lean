/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Obstruction

/-!
# Excluding nontrivial finite members
-/

open DistinguishingSet

variable {C : (G : Type) → [Group G] → Prop}

example (hC : HasWitnesses C) (hb : HasSmallOrbits C) :
    ∀ (F : Type) [Group F] [Finite F], C F → Subsingleton F :=
  obstruction hC hb

example (hC : HasWitnesses C) (h : C (Equiv.Perm Bool)) : ¬ HasSmallOrbits C := by
  intro hb
  have he := (obstruction hC hb _ h).elim (Equiv.swap true false) 1
  simpa using DFunLike.congr_fun he true

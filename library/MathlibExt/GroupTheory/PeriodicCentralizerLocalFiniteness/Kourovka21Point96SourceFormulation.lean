/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kourovka Notebook Problem 21.96
-/
module

public import Mathlib.GroupTheory.Torsion
public import MathlibExt.GroupTheory.LocallyFinite

@[expose] public section

namespace OpenConjectures.GroupTheory.KourovkaProblem21Point96SourceFormulation

open Group (IsInvolution HasEvenOrder IsLocallyFinite)

universe u

/-- Mazurov's question: the asserted implication for periodic groups with an involution. -/
def statement : Prop :=
  ∀ (G : Type u) [Group G],
      IsMulTorsion G →
      (∃ t : G, IsInvolution t) →
      (∀ g : G, HasEvenOrder g →
        IsLocallyFinite (Subgroup.centralizer ({g} : Set G))) →
      IsLocallyFinite G

end OpenConjectures.GroupTheory.KourovkaProblem21Point96SourceFormulation

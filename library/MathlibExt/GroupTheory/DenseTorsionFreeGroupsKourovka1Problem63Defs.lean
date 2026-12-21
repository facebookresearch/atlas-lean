/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

/-- The subgroup `H` is isolated: `xⁿ ∈ H` with `n ≥ 1` implies `x ∈ H`. -/
def IsIsolated {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ (x : G) (n : ℕ), 0 < n → x ^ n ∈ H → x ∈ H

/-- `G` is dense: its only isolated subgroups are the trivial subgroup and `G` itself. -/
def IsDense (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, IsIsolated H → H = ⊥ ∨ H = ⊤

/-- `G` is locally cyclic: every finitely generated subgroup is cyclic. -/
def IsLocallyCyclic (G : Type) [Group G] : Prop :=
  ∀ s : Finset G, IsCyclic (Subgroup.closure (s : Set G))

/-- Kourovka 1.63(a) (P. G. Kontorovich): there is a dense torsion-free group that is not locally
cyclic. -/
def existsDenseTorsionFreeNotLocallyCyclic : Prop :=
  ∃ (G : Type) (_ : Group G), IsMulTorsionFree G ∧ IsDense G ∧ ¬ IsLocallyCyclic G

end MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

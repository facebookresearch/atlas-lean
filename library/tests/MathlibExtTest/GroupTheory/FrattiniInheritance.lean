/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FrattiniInheritance

/-!
# Tests for Frattini subgroups of finite groups
-/

open Subgroup

variable {G : Type*} [Group G] [Finite G]

-- Pulling back the quotient formula recovers the original Frattini subgroup.
example {N : Subgroup G} [N.Normal] (h : N ≤ frattini G) :
    (frattini (G ⧸ N)).comap (QuotientGroup.mk' N) = frattini G := by
  rw [← QuotientGroup.map_frattini_of_le_frattini h, comap_map_eq, QuotientGroup.ker_mk',
    sup_of_le_left h]

-- In the full Frattini quotient no nonidentity derived element is central.
example : center (G ⧸ frattini G) ⊓ commutator (G ⧸ frattini G) = ⊥ := by
  apply bot_unique
  apply (center_inf_commutator_le_frattini _).trans
  rw [← QuotientGroup.map_frattini_of_le_frattini (N := frattini G) le_rfl,
    QuotientGroup.map_mk'_self]

-- Triviality of the Frattini subgroup passes to normal subgroups.
example (N : Subgroup G) [N.Normal] (h : frattini G = ⊥) : frattini N = ⊥ := by
  apply (map_eq_bot_iff_of_injective _ N.subtype_injective).mp
  exact bot_unique (N.map_frattini_subtype_le.trans h.le)

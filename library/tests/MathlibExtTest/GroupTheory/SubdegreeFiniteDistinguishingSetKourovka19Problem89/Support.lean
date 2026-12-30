/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Support

/-!
# Minimum support ≥ 10 in doubly transitive groups of degree 66 not containing A₆₆
-/

open DistinguishingSet MulAction Equiv Finset

example {P : Subgroup (Perm (Fin 66))} (h₂ : IsMultiplyPretransitive P (Fin 66) 2)
    (h : ¬alternatingGroup (Fin 66) ≤ P) (g : P) (hg : g ≠ 1) :
    10 ≤ #g.val.support := by
  have b := support_bound h₂ h g.property (fun he => hg (Subtype.ext he))
  rw [Fintype.card_fin] at b
  by_contra! hlt
  have := b.trans (Nat.pow_le_pow_left (show #g.val.support - 1 ≤ 8 by omega) _)
  exact (by decide : ¬(66 - 1 ≤ 8 ^ 2)) this

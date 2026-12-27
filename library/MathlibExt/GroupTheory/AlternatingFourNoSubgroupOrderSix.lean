/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# The alternating group of degree four has no subgroup of order six

This module proves that no subgroup of `alternatingGroup (Fin 4)` has cardinality `6`.

## Main statements

* `WantedExt.GroupTheory.AlternatingFourNoSubgroupOrderSixWanted.`
  `alternatingGroup_four_subgroup_card_ne_six`:
  every subgroup `H` of `alternatingGroup (Fin 4)` satisfies `Nat.card H ≠ 6`.
-/

@[expose] public section

namespace WantedExt.GroupTheory.AlternatingFourNoSubgroupOrderSixWanted

/--
**The alternating group of degree four has no subgroup of order six.** Every subgroup $H$ of
the alternating group $A_4$ on $\{0, 1, 2, 3\}$ satisfies $|H| \ne 6$.

Source: Thomas W. Judson, *Abstract Algebra: Theory and Applications*, edition dated
August 4, 2026, Chapter 6, Proposition 6.2.7, p. 80.
-/
public theorem alternatingGroup_four_subgroup_card_ne_six
    (H : Subgroup (alternatingGroup (Fin 4))) : Nat.card H ≠ 6 := by
  intro hcard
  have hA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup (α := Fin 4), show Nat.card (Fin 4) = 4 by simp]
    norm_num [Nat.factorial]
  have hidx : H.index = 2 := by
    have hmul := Subgroup.card_mul_index H
    rw [hcard, hA4] at hmul
    omega
  let _ : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hsq : ∀ g : alternatingGroup (Fin 4), g ^ 2 ∈ H := by
    intro g
    rw [← QuotientGroup.eq_one_iff]
    have hq : Nat.card (alternatingGroup (Fin 4) ⧸ H) = 2 := by
      rw [← Subgroup.index_eq_card, hidx]
    change (QuotientGroup.mk g : alternatingGroup (Fin 4) ⧸ H) ^ 2 = 1
    rw [← hq]
    exact pow_card_eq_one'
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro g hg
    have hcube_coe : ((g : Equiv.Perm (Fin 4)) ^ 3) = 1 := by
      rw [← hg.orderOf]
      exact pow_orderOf_eq_one _
    have hcube : g ^ 3 = 1 := Subtype.ext (by simpa using hcube_coe)
    have hg_eq : g = (g ^ 2) ^ 2 := by
      calc g = g * 1 := (mul_one g).symm
        _ = g * g ^ 3 := by rw [hcube]
        _ = (g ^ 2) ^ 2 := by group
    rw [hg_eq]
    exact hsq (g ^ 2)
  rw [htop] at hcard
  have htop_card : Nat.card (⊤ : Subgroup (alternatingGroup (Fin 4))) = 12 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hA4]
  omega

end WantedExt.GroupTheory.AlternatingFourNoSubgroupOrderSixWanted

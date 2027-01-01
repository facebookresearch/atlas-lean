/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Paired subdegrees and even order

For a faithful transitive action of a finite group on a nonempty finite set, paired suborbits
have equal size. The group has even order exactly when some off-diagonal orbit on ordered pairs
contains a pair and its reverse.
-/

namespace MulAction

variable (G X : Type*) [Group G] [Finite G] [MulAction G X]

private theorem paired_subdegrees [Finite X] [Nonempty X] [IsPretransitive G X] (x y : X) :
    (orbit (stabilizer G x) y).ncard = (orbit (stabilizer G y) x).ncard := by
  -- Both subdegrees have the same two-point stabilizer as denominator.
  apply Nat.eq_of_mul_eq_mul_right
    (show 0 < Nat.card ↥(stabilizer G y ⊓ stabilizer G x) from Nat.card_pos)
  simp only [← index_stabilizer, ← stabilizer_subgroupOf]
  rw [← Subgroup.relIndex, ← Subgroup.relIndex, Subgroup.relIndex_mul_card, inf_comm,
    Subgroup.relIndex_mul_card]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card X from Nat.card_pos)
  simpa only [index_stabilizer_of_transitive] using
    (stabilizer G x).index_mul_card.trans (stabilizer G y).index_mul_card.symm

private theorem two_dvd_card_iff_exists_pair_reversal [FaithfulSMul G X] :
    2 ∣ Nat.card G ↔ ∃ x y : X, x ≠ y ∧ (y, x) ∈ orbit G (x, y) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 h
    obtain ⟨hsq, hne⟩ := orderOf_eq_prime_iff.mp hg
    obtain ⟨x, hx⟩ := not_forall.mp (mt (faithfulSMul_iff.mp ‹FaithfulSMul G X› g) hne)
    refine ⟨x, g • x, Ne.symm hx, g, Prod.ext rfl ?_⟩
    change g • g • x = x
    rw [← mul_smul, ← pow_two, hsq, one_smul]
  · rintro ⟨x, y, hxy, g, hg⟩
    -- The element interchanging the two points need not itself be an involution.
    have hx : g • x = y := congrArg Prod.fst hg
    have hy : g • y = x := congrArg Prod.snd hg
    have hperiod : Function.minimalPeriod (g • ·) x = 2 := by
      apply Function.minimalPeriod_eq_prime
      · rw [isPeriodicPt_smul_iff, pow_two, mul_smul, hx, hy]
      · exact fun hfix => hxy (hfix.symm.trans hx)
    rw [← hperiod, ← pow_smul_eq_iff_minimalPeriod_dvd, pow_card_eq_one', one_smul]

/-- Let a finite group $G$ act faithfully and transitively on a nonempty finite set $X$.
Write $G_x$ for the stabilizer of $x$. For all $x,y\in X$, the suborbits $G_x\cdot y$ and
$G_y\cdot x$ have equal size. The order of $G$ is even if and only if some distinct $x,y\in X$
satisfy $(y,x)\in G\cdot(x,y)$ for the diagonal action on $X\times X$.

Source: John D. Dixon and Brian Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
Springer, 1996, ISBN 978-0-387-94599-6. -/
public theorem paired_subdegrees_and_even_card_iff [Finite X] [Nonempty X] [IsPretransitive G X]
    [FaithfulSMul G X] :
    (∀ x y : X, (orbit (stabilizer G x) y).ncard = (orbit (stabilizer G y) x).ncard) ∧
      (2 ∣ Nat.card G ↔ ∃ x y : X, x ≠ y ∧ (y, x) ∈ orbit G (x, y)) :=
  ⟨paired_subdegrees G X, two_dvd_card_iff_exists_pair_reversal G X⟩

end MulAction

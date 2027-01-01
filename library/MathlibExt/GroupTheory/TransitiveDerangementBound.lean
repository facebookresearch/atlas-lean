/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Linarith

/-!
# The Cameron–Cohen bound on derangements

In a transitive action of a finite group on `n ≥ 2` points, at least a fraction `1 / n`
of the group elements fix no point.
-/

namespace MulAction

/-- **Cameron–Cohen bound on derangements.** Let a finite group $G$ act transitively on a finite
set $X$ of size $n \ge 2$. Let $D$ be the set of elements of $G$ that fix no point of $X$.
Then $n |D| \ge |G|$. The action need not be faithful.

Source: [P. J. Cameron and A. M. Cohen, *On the number of fixed point free elements in a
permutation group* (Discrete Mathematics 106–107, 1992, pp. 135–138)][CameronCohen1992]. -/
public theorem card_group_le_card_mul_card_derangements (G X : Type*) [Group G] [Finite G]
    [Finite X] [Nontrivial X] [MulAction G X] [IsPretransitive G X] :
    Nat.card G ≤ Nat.card X * Nat.card {g : G // ∀ x : X, g • x ≠ x} := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  let f (g : G) := Fintype.card (fixedBy X g)
  let n := Fintype.card X
  -- Burnside's lemma on points: there is just one orbit.
  have hfirst : ∑ g : G, f g = Fintype.card G := by
    let := Fintype.ofFinite (orbitRel.Quotient G X)
    have hone := Fintype.card_eq_one_iff_nonempty_unique.mpr
      ((pretransitive_iff_unique_quotient_of_nonempty G X).mp inferInstance)
    simpa only [hone, one_mul] using sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  -- On ordered pairs the diagonal and its complement give at least two orbits.
  have hsecond : 2 * Fintype.card G ≤ ∑ g : G, f g ^ 2 := by
    let := Fintype.ofFinite (orbitRel.Quotient G (X × X))
    have htwo : 2 ≤ Fintype.card (orbitRel.Quotient G (X × X)) := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      refine Fintype.one_lt_card_iff.mpr ⟨⟦(x, y)⟧, ⟦(x, x)⟧, fun h => ?_⟩
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
      exact hxy ((congrArg Prod.fst hg).symm.trans (congrArg Prod.snd hg))
    have hpairs (g : G) : f g ^ 2 = Fintype.card (fixedBy (X × X) g) := by
      let e : fixedBy (X × X) g ≃ fixedBy X g × fixedBy X g :=
        (Equiv.subtypeEquivRight fun _ => Prod.ext_iff).trans
          (Equiv.Set.prod (fixedBy X g) (fixedBy X g))
      rw [Fintype.card_congr e, Fintype.card_prod, sq]
    simp_rw [hpairs]
    rw [sum_card_fixedBy_eq_card_orbits_mul_card_group]
    exact Nat.mul_le_mul_right _ htwo
  -- For a positive fixed-point count, (f - 1)(n - f) is nonnegative.
  have hbound (g : G) : f g ^ 2 + n ≤
      (n + 1) * f g + n * (if ∀ x : X, g • x ≠ x then 1 else 0) := by
    have hzero : f g = 0 ↔ ∀ x : X, g • x ≠ x := by
      simp only [f, Fintype.card_eq_zero_iff, Set.isEmpty_coe_sort,
        Set.eq_empty_iff_forall_notMem, mem_fixedBy]
    split
    · next h => simp [hzero.mpr h]
    · next h =>
      have hpos := Nat.pos_of_ne_zero (mt hzero.mp h)
      have hle : f g ≤ n := Fintype.card_subtype_le _
      nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hbound g)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum, hfirst, ← Finset.card_filter] at hsum
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change Fintype.card G ≤ n * _
  linarith only [hsum, hsecond]

end MulAction

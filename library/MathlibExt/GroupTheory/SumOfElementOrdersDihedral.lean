/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import MathlibExt.GroupTheory.SumOfElementOrdersNormalized

import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.NonabelianOrderPQ
import MathlibExt.GroupTheory.SumOfElementOrdersPrimePower

/-!
# The sum of element orders of a dihedral group

Write $D_n$ for the dihedral group of order $2n$, including the cases $n=1,2$.
The cyclic group $C_n$ is the additive group of residues modulo $n$ in multiplicative notation.
-/

namespace Group

open DihedralGroup

private theorem dihedral_sum (n : ℕ) [NeZero n] :
    sumOfElementOrders (DihedralGroup n) =
      sumOfElementOrders (Multiplicative (ZMod n)) + 2 * n := by
  unfold sumOfElementOrders
  rw [← (DihedralGroup.equivSum (n := n)).symm.sum_comp (fun x => orderOf x),
    Fintype.sum_sum_type]
  change (∑ i : ZMod n, orderOf (r i)) + (∑ i : ZMod n, orderOf (sr i)) = _
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_equiv Multiplicative.ofAdd _ _ fun i => ?_
    rw [orderOf_r, orderOf_ofAdd_eq_addOrderOf]
    simpa only [ZMod.natCast_zmod_val] using (ZMod.addOrderOf_coe i.val (NeZero.ne n)).symm
  · simp [ZMod.card, Nat.mul_comm]

private theorem dihedral_prime_sum (p : ℕ) [NeZero p] (hp : p.Prime) :
    sumOfElementOrders (DihedralGroup p) = p ^ 2 + p + 1 := by
  have hc := sum_of_element_orders_prime_pow (Multiplicative (ZMod p)) hp (a := 1)
    (by rw [Fintype.card_multiplicative, ZMod.card, pow_one])
  rw [dihedral_sum]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p + 1 by omega)
  rw [Nat.mul_add, hc]
  ring

open MathlibExt.GroupTheory.NonabelianOrderPQWanted

private theorem triangle_iso : Nonempty (Equiv.Perm (Fin 3) ≃* DihedralGroup 3) := by
  apply (nonabelian_order_pq_classification.{0, 0, 0, 0, 0, 0, 0}
    (p := 2) (q := 3) Nat.prime_two Nat.prime_three (by decide) (by decide)).2.1
  · simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  · simp [Nat.card_eq_fintype_card, DihedralGroup.card]
  · rw [Equiv.Perm.isMulCommutative_iff_card_le_two, Nat.card_fin]
    decide
  · exact DihedralGroup.not_commutative (by decide) (by decide)

/-- For each positive $n$, the sum of element orders of $D_n$ is that of $C_n$ plus $2n$.
For an odd prime $p$ it is $p^2+p+1$. Dividing by the square of the group order gives
$(p^2+p+1)/(4p^2)\le 13/36$, with equality exactly at $p=3$. The symmetric group on three
letters is isomorphic to $D_3$ and has order sum $13$. The formulas are derived here. -/
public theorem sum_of_element_orders_dihedral :
    (∀ (n : ℕ) [NeZero n], sumOfElementOrders (DihedralGroup n) =
      sumOfElementOrders (Multiplicative (ZMod n)) + 2 * n) ∧
    (∀ (p : ℕ) [NeZero p], p.Prime → Odd p →
      sumOfElementOrders (DihedralGroup p) = p ^ 2 + p + 1 ∧
      squareNormalizedSumOfElementOrders (DihedralGroup p) =
        ((p : ℚ) ^ 2 + p + 1) / (4 * (p : ℚ) ^ 2) ∧
      squareNormalizedSumOfElementOrders (DihedralGroup p) ≤ 13 / 36 ∧
      (squareNormalizedSumOfElementOrders (DihedralGroup p) = 13 / 36 ↔ p = 3)) ∧
    Nonempty (Equiv.Perm (Fin 3) ≃* DihedralGroup 3) ∧
    sumOfElementOrders (Equiv.Perm (Fin 3)) = 13 := by
  refine ⟨@dihedral_sum, ?_, triangle_iso, ?_⟩
  · intro p inst hp ho
    have hs := dihedral_prime_sum p hp
    have hn : squareNormalizedSumOfElementOrders (DihedralGroup p) =
        ((p : ℚ) ^ 2 + p + 1) / (4 * (p : ℚ) ^ 2) := by
      rw [squareNormalizedSumOfElementOrders, hs, DihedralGroup.card]
      push_cast
      ring
    refine ⟨hs, hn, ?_⟩
    rw [hn]
    by_cases h : p = 3
    · subst p
      norm_num
    have h3 : 3 < p := by
      have := hp.two_le
      obtain ⟨k, hk⟩ := ho
      omega
    have hq : (3 : ℚ) < p := by exact_mod_cast h3
    have hlt : ((p : ℚ) ^ 2 + p + 1) / (4 * (p : ℚ) ^ 2) < 13 / 36 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 4 * (p : ℚ) + 3 by positivity)]
    exact ⟨hlt.le, iff_of_false hlt.ne h⟩
  · obtain ⟨e⟩ := triangle_iso
    calc
      sumOfElementOrders (Equiv.Perm (Fin 3)) = sumOfElementOrders (DihedralGroup 3) :=
        Fintype.sum_equiv e.toEquiv (fun x => orderOf x) (fun y => orderOf y)
          fun x => (e.orderOf_eq x).symm
      _ = 13 := by norm_num [dihedral_prime_sum 3 Nat.prime_three]

end Group

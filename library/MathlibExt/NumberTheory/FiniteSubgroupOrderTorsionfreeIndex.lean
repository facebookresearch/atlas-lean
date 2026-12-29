/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Finite subgroups and the index of a torsion-free subgroup

## References

* P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
  Proposition 4.40 and Exercise 4.30, p. 150.
-/

namespace MetaMathlibExt

/-- **Finite subgroup orders divide the index of every finite-index torsion-free subgroup.**
Let $H$ be a torsion-free subgroup of finite index in a group $G$. For every finite
subgroup $F$ of $G$, the order of $F$ divides $[G:H]$. The subgroup $H$ need not be normal.
The finite-index hypothesis follows the source; Lean does not need it, since the index of a
subgroup of infinite index is defined to be $0$ and every natural number divides $0$.

Source: P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
Proposition 4.40, p. 150, states the divisibility. The proof is posed as Exercise 4.30
and is derived here. -/
public theorem finite_subgroup_order_dvd_torsionfree_index {G : Type*} [Group G]
    (H : Subgroup G) [_hH : H.FiniteIndex] [IsMulTorsionFree H] (F : Subgroup G) [Finite F] :
    Nat.card F ∣ H.index := by
  classical
  have free (x : G ⧸ H) : MulAction.stabilizer F x = ⊥ := by
    apply eq_bot_iff.mpr; intro a ha; rw [Subgroup.mem_bot]
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    have hg : (↑(g:G) : G ⧸ H)=((a.val*g : G) : G ⧸ H) :=
      (MulAction.mem_stabilizer_iff.mp ha).symm
    let u : H := ⟨g⁻¹*(a.val*g),QuotientGroup.eq.mp hg⟩
    have hu : u ^ (orderOf a)=1 := by
      apply Subtype.ext; change (g⁻¹*(a.val*g))^orderOf a=1
      have eqn := @conj_pow G _ (orderOf a) g⁻¹ a.val
      simp only [inv_inv] at eqn; rw [← mul_assoc,eqn]
      have he := congrArg Subtype.val (pow_orderOf_eq_one a)
      change a.val^orderOf a=1 at he; rw [he]; group
    have ho := IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (orderOf_pos a).ne'
      (Commute.one_right u)
      (hu.trans (one_pow _).symm)
    have hz := congrArg Subtype.val ho; change g⁻¹*(a.val*g)=1 at hz
    apply Subtype.ext; change a.val=1
    simpa only [mul_inv_cancel_left, mul_one, mul_inv_cancel_right, mul_inv_cancel] using
      congrArg (fun z ↦ (g*z)*g⁻¹) hz
  have c := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd free)
  rw [Nat.card_prod] at c; exact ⟨_,c.trans (mul_comm ..)⟩

end MetaMathlibExt

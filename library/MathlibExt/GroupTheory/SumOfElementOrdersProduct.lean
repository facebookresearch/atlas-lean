/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SumOfElementOrders
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Equality in the direct-product bound for sums of element orders

If a prime divides both group orders, Cauchy's theorem gives a pair of elements whose order in
the product is that prime, strictly less than the product of their orders.
-/

namespace Group

/-- **Equality in the direct-product order-sum bound.**
For finite groups $G$ and $H$, including trivial groups, the sum of element orders in $G\times H$
is the product of the two sums if and only if the group orders are coprime.

See also M. Baniasad Azad and B. Khosravi, On two conjectures about the sum of element orders,
arXiv:1905.00815 (not read; unverified).
See also M. Tărnăuceanu, Detecting structural properties of finite groups by the sum of element
orders, arXiv:1904.03340 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem sumOfElementOrders_prod_eq_iff (G H : Type*) [Group G] [Group H]
    [Fintype G] [Fintype H] :
    sumOfElementOrders (G × H) = sumOfElementOrders G * sumOfElementOrders H ↔
      Nat.Coprime (Fintype.card G) (Fintype.card H) := by
  unfold sumOfElementOrders
  rw [Finset.sum_mul_sum,
    ← Fintype.sum_prod_type' (fun x : G => fun y : H => orderOf x * orderOf y)]
  have hle (x : G × H) (_ : x ∈ Finset.univ) : orderOf x ≤ orderOf x.1 * orderOf x.2 := by
    obtain ⟨x, y⟩ := x
    rw [Prod.orderOf_mk]
    exact Nat.lcm_le_mul (orderOf_pos _) (orderOf_pos _)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro he
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p (hd.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card p (hd.trans (Nat.gcd_dvd_right _ _))
    have hxy := he (x, y) (Finset.mem_univ _)
    simp only [Prod.orderOf_mk, hx, hy, Nat.lcm_self] at hxy
    exact (lt_mul_of_one_lt_right hp.pos hp.one_lt).ne hxy
  · rintro h ⟨x, y⟩ _
    rw [Prod.orderOf_mk]
    exact (h.of_dvd orderOf_dvd_card orderOf_dvd_card).lcm_eq_mul

end Group

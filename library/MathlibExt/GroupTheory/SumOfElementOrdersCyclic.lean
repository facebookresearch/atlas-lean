/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import MathlibExt.GroupTheory.SumOfElementOrders

/-!
# The divisor formula for cyclic-group order sums

Partition a finite cyclic group into fibers of `orderOf`. Lagrange's theorem puts each
order among the divisors of the group cardinality, and Mathlib counts each fiber by Euler's
totient function (`IsCyclic.card_orderOf_eq_totient`).
-/

open scoped BigOperators

public section

namespace Group

/-- The sum of element orders in a finite cyclic group is the sum of $d\,\varphi(d)$
over the positive divisors $d$ of its cardinality. This includes the trivial group:
its only divisor and its only element order are both one. -/
theorem sum_of_element_orders_eq_sum_divisors (G : Type*) [Group G] [Fintype G] [IsCyclic G] :
    sumOfElementOrders G = ∑ d ∈ (Fintype.card G).divisors, d * Nat.totient d := by
  have hmem (g : G) : orderOf g ∈ (Fintype.card G).divisors :=
    Nat.mem_divisors.mpr ⟨orderOf_dvd_card (x := g), Fintype.card_ne_zero⟩
  calc
    sumOfElementOrders G =
        ∑ d ∈ (Fintype.card G).divisors, ∑ g ∈ Finset.univ.filter (fun g : G ↦ orderOf g = d), d :=
      (Finset.sum_fiberwise_of_maps_to' (fun g _ ↦ hmem g) id).symm
    _ = ∑ d ∈ (Fintype.card G).divisors, d * Nat.totient d := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.sum_const_nat (fun _ _ ↦ rfl),
        IsCyclic.card_orderOf_eq_totient (Nat.dvd_of_mem_divisors hd), mul_comm]

end Group

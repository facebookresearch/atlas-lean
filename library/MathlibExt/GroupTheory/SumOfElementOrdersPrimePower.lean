/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SumOfElementOrdersCyclic
import Mathlib.Tactic.Ring

/-!
# Sum of element orders in a cyclic group of prime-power order

For a cyclic group of order $p^a$ with $p$ prime and $a \ge 1$, the sum of element orders
multiplied by $p+1$ is $p^{2a+1}+1$.
-/

namespace Group

/-- Let $G$ be a finite cyclic group of order $p^a$, where $p$ is prime and $a \ge 1$.
The sum $\psi(G)$ of the orders of all elements of $G$ satisfies
$(p+1)\psi(G)=p^{2a+1}+1$. The lower bound on $a$ restricts the statement to nontrivial
groups and is not needed for the identity.

Source: [M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element
orders* (Lemma 1.2(1))][tarnauceanu2019detecting] (not read; unverified). -/
public theorem sum_of_element_orders_prime_pow (G : Type*) [Group G] [Fintype G] [IsCyclic G]
    {p a : ℕ} (hp : p.Prime) (_ha : 1 ≤ a) (hG : Fintype.card G = p ^ a) :
    (p + 1) * sumOfElementOrders G = p ^ (2 * a + 1) + 1 := by
  rw [sum_of_element_orders_eq_sum_divisors, hG, Nat.sum_divisors_prime_pow hp]
  clear hG _ha
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.totient_prime_pow_succ hp]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one q]
    ring

end Group

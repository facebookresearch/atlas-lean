/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.InputOutput.CobbDouglasEconomy

/-!
# Second-order interconnectivity in a production network

A supplier contributes through pairs of other sectors that use its good. Each customer's
input share is weighted by that customer's own degree as a supplier.
-/

@[expose] public section

open Domains.Economics.InputOutput.CobbDouglasEconomy Finset

namespace SharedSuppliers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Second-order interconnectivity coefficient.** In a finite Cobb–Douglas input–output
economy, let $w_{ji}$ be the share of good $i$ in sector $j$'s inputs and let
$d_i=\sum_j w_{ji}$ be the degree of sector $i$, including its own purchases. Then

$$\tau_2(W)=\sum_i\sum_{j\ne i}\sum_{k\notin\{i,j\}} w_{ji}w_{ki}d_jd_k.$$

For each supplier $i$, the customer pairs $(j,k)$ and $(k,j)$ count separately.

Source: [D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, *The network origins of
aggregate fluctuations* (§3.4, Definition 3 and equation (9), p. 1993)][acemoglu2012network]
(not read; unverified). -/
def coefficient (E : Economy ι) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
    E.W j i * E.W k i * E.degree j * E.degree k

/-- In a finite Cobb–Douglas input–output economy, `Economy.degree` is the column sum
$d_i=\sum_j w_{ji}$. The coefficient sums $w_{ji}w_{ki}d_jd_k$ over ordered triples with
$j\ne i$, $k\ne i$ and $k\ne j$, exactly the restrictions imposed by the two erasures.
Equivalently, writing $x_{ji}=w_{ji}d_j$, the coefficient is

$$\sum_i\left(\left(\sum_{j\ne i}x_{ji}\right)^2-\sum_{j\ne i}x_{ji}^2\right).$$

Source: [The Mathlib Community, *Mathlib* (Finset.mem_erase, Finset.sum_mul_sum,
Finset.sum_sub_distrib and Finset.sum_erase_eq_sub)][mathlib-v4-36-0]. -/
theorem rules (E : Economy ι) :
    (∀ i, E.degree i = ∑ j, E.W j i) ∧
    coefficient E = (∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
      E.W j i * E.W k i * E.degree j * E.degree k) ∧
    (∀ i j k : ι, j ∈ univ.erase i ∧ k ∈ (univ.erase i).erase j ↔
      j ≠ i ∧ k ≠ i ∧ k ≠ j) ∧
    coefficient E = ∑ i, ((∑ j ∈ univ.erase i, E.W j i * E.degree j) ^ 2 -
      ∑ j ∈ univ.erase i, (E.W j i * E.degree j) ^ 2) := by
  refine ⟨fun _ ↦ rfl, rfl, fun _ _ _ ↦ by simp [and_comm], ?_⟩
  unfold coefficient
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sq, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sq, ← sum_erase_eq_sub hj]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_mul_mul_comm]

end SharedSuppliers

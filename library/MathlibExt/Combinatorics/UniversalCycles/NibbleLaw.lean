/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Exact finite product probabilities for proposing tiles independently
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Product weight of a marking.** For arbitrary rational weights $p_i$, a Boolean marking $b$
has weight $\prod_{i:b_i=1}p_i\prod_{i:b_i=0}(1-p_i)$. The empty product is one. If $0\le
p_i\le1$ for every $i$, these weights give the law of independent Bernoulli marks; without that
restriction outcome weights can be negative.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: random selection; finite product form used here)][glockKuhnLoOsthus2023]. -/
@[expose] public def proposalMass {I : Type*} [Fintype I] (p : I → ℚ) (b : I → Bool) : ℚ :=
  ∏ i, if b i then p i else 1 - p i

private theorem product_event {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℚ)
    (ok : I → Bool → Prop)
    [∀ i, DecidablePred (ok i)] :
    (∑ b : I → Bool, if ∀ i, ok i (b i) then proposalMass p b else 0) =
      ∏ i, ∑ z : Bool, if ok i z then (if z then p i else 1 - p i) else 0 := by
  classical
  rw [Fintype.prod_sum (fun i (z : Bool) ↦ if ok i z then (if z then p i else 1 - p i) else 0)]
  apply Finset.sum_congr rfl; intro b _
  simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const, proposalMass]

/-- **Product weights under disjoint prescriptions.** For disjoint index sets $A,B$ and arbitrary
rational $p_i$, the sum of the outcome weights over markings that mark all of $A$ and none of $B$
equals $\prod_{i\in A}p_i\prod_{j\in B}(1-p_j)$. An empty prescription has total weight one. When
every $p_i\in[0,1]$ this is an independent-marking probability; the identity itself has no
interval hypothesis.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: random selection; independent prescriptions)][glockKuhnLoOsthus2023]. -/
public theorem proposal_prescription {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℚ)
    (A B : Finset I) (sep : Disjoint A B) :
    (∑ b : I → Bool, if (∀ i ∈ A, b i = true) ∧ (∀ j ∈ B, b j = false) then proposalMass p b
      else 0) = (∏ i ∈ A, p i) * ∏ j ∈ B, (1 - p j) := by
  classical
  let ok (i : I) (z : Bool) := (i ∈ A → z = true) ∧ (i ∈ B → z = false)
  have eq (b : I → Bool) : ((∀ i ∈ A, b i = true) ∧ (∀ j ∈ B, b j = false)) ↔ ∀ i, ok i (b i) :=
    ⟨fun h i ↦ ⟨h.1 i,h.2 i⟩,fun h ↦ ⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩⟩
  have each (i : I) : (∑ z : Bool, if ok i z then (if z then p i else 1 - p i) else 0) =
      (if i ∈ A then p i else 1) * (if i ∈ B then 1 - p i else 1) := by
    rw [Fintype.sum_bool]; by_cases a : i ∈ A
    · have b := Finset.disjoint_left.mp sep a; simp [ok,a,b]
    · by_cases b : i ∈ B <;> simp [ok,a,b]
  calc
    _ = ∑ b : I → Bool, if ∀ i, ok i (b i) then proposalMass p b else 0 :=
      Finset.sum_congr rfl fun b _ ↦ by simp only [eq]
    _ = _ := (product_event p ok).trans (by
      simp only [each, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter])

end MathlibExt.Combinatorics.UniversalCycles

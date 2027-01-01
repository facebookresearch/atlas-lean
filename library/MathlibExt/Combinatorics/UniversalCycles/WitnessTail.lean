/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.NibbleLaw
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Counting all subcertificates of a disjoint marked witness family
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Tail bound from disjoint certificates.** Independently mark the indices with rational
probabilities $p_i\in[0,1]$. Suppose every bad outcome has at least $s$ witnesses from a finite
set $D$, whose supports $F_j$ are pairwise disjoint within that certificate and entirely marked.
Put $q_j=\prod_{i\in F_j}p_i$. Then $2^s\Pr(\mathrm{bad})\le\prod_{j\in D}(1+q_j)$. Witnesses
need not be disjoint across different certificates.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; disjoint witness counting)][glockKuhnLoOsthus2023]. -/
public theorem disjoint_proposal_tail {I J : Type*} [Fintype I] [DecidableEq I] (p : I → ℚ)
    (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (D : Finset J) (F : J → Finset I) (s : ℕ)
    (bad : (I → Bool) → Prop) [DecidablePred bad]
    (cert : ∀ b, bad b → ∃ B ⊆ D, s ≤ B.card ∧ (↑B : Set J).PairwiseDisjoint F ∧
      ∀ j ∈ B, ∀ i ∈ F j, b i = true) :
    (∑ b, if bad b then proposalMass p b else 0) * (2 : ℚ) ^ s ≤
      ∏ j ∈ D, (1 + ∏ i ∈ F j, p i) := by
  classical
  let G := D.powerset.filter fun B : Finset J ↦ (↑B : Set J).PairwiseDisjoint F
  let ok (b : I → Bool) (B : Finset J) := ∀ i ∈ B.biUnion F, b i = true
  let count (b : I → Bool) := (G.filter (ok b)).card
  have nn (b) : 0 ≤ proposalMass p b := by
    apply Finset.prod_nonneg; intro i _; split_ifs
    · exact (valid i).1
    · exact sub_nonneg.mpr (valid i).2
  have power (b) (hb : bad b) : 2 ^ s ≤ count b := by
    obtain ⟨B,bd,size,sep,marks⟩ := cert b hb
    have inc : B.powerset ⊆ G.filter (ok b) := by
      intro A ha; have sub := Finset.mem_powerset.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (sub.trans bd),
        fun i hi j hj ij ↦ sep (sub hi) (sub hj) ij⟩,?_⟩
      intro i hi; obtain ⟨j,hj,hit⟩ := Finset.mem_biUnion.mp hi; exact marks j (sub hj) i hit
    have le := Finset.card_le_card inc; rw [Finset.card_powerset] at le
    exact (Nat.pow_le_pow_right (by decide) size).trans le
  have shape (b) : (if bad b then proposalMass p b else 0) * (2 : ℚ) ^ s ≤
      ∑ B ∈ G, if ok b B then proposalMass p b else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; change _ ≤ count b * proposalMass p b
    by_cases h : bad b
    · rw [ite_eq_left h, mul_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast power b h)
        (nn b)
    · rw [ite_eq_right h, zero_mul]; exact mul_nonneg (Nat.cast_nonneg _) (nn b)
  rw [Finset.sum_mul]; apply (Finset.sum_le_sum fun b _ ↦ shape b).trans
  rw [Finset.sum_comm, Finset.prod_one_add]
  calc
    _ = ∑ B ∈ G, ∏ j ∈ B, ∏ i ∈ F j, p i := Finset.sum_congr rfl fun B hB ↦ by
      have eq := proposal_prescription p (B.biUnion F) ∅ (by simp)
      simpa only [Finset.notMem_empty,false_implies,implies_true,and_true, Finset.prod_empty,
        mul_one,Finset.prod_biUnion (Finset.mem_filter.mp hB).2,ok] using eq
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun B _ _ ↦
      Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun i _ ↦ (valid i).1)

end MathlibExt.Combinatorics.UniversalCycles

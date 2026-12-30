/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.CommutingProbability
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith

/-!
# Bounds on the commuting probability of a finite group

`card_comm_eq_sum_card_centralizer` counts ordered commuting pairs by centralizer orders.
`commProb_le_five_eighths` bounds the commuting probability of a nonabelian group.
`Subgroup.commProb_le_subgroup` compares a group with any of its subgroups.
-/

open Subgroup

variable {G : Type*} [Group G]

-- Count ordered commuting pairs by their first coordinate.
public lemma card_comm_eq_sum_card_centralizer (G : Type*) [Group G] [Fintype G] :
    Nat.card {p : G × G // Commute p.1 p.2} = ∑ x : G, Nat.card (centralizer {x}) := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype Commute), Nat.card_sigma]
  refine Finset.sum_congr rfl fun x _ ↦ Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
  exact Commute.symm_iff.trans mem_centralizer_singleton_iff.symm

private lemma four_mul_card_center_le [Finite G] (hG : ¬ IsMulCommutative G) :
    4 * Nat.card (center G) ≤ Nat.card G := by
  have hZ : center G ≠ ⊤ := mt center_eq_top_iff.mp hG
  have h₁ := one_lt_index_of_ne_top hZ
  have h₄ : 4 ≤ (center G).index := by
    by_contra! h
    have hp : Nat.Prime (center G).index := by
      rcases (show (center G).index = 2 ∨ (center G).index = 3 by omega) with h₂ | h₃
      · exact h₂.symm ▸ Nat.prime_two
      · exact h₃.symm ▸ Nat.prime_three
    have : Fact (center G).index.Prime := ⟨hp⟩
    have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (center G).index_eq_card.symm
    exact hG (isMulCommutative_of_isCyclic_quotient_center_self G)
  exact (Nat.mul_le_mul_right _ h₄).trans_eq (center G).index_mul_card

private lemma twice_card_comm_le (G : Type*) [Group G] [Finite G] :
    2 * Nat.card {p : G × G // Commute p.1 p.2} ≤
      Nat.card G ^ 2 + Nat.card (center G) * Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  rw [card_comm_eq_sum_card_centralizer, Finset.mul_sum]
  calc
    _ ≤ ∑ x : G, (Nat.card G + if x ∈ center G then Nat.card G else 0) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with hx
      · rw [two_mul]
        exact Nat.add_le_add (card_le_card_group _) (card_le_card_group _)
      · have hc : centralizer {x} ≠ ⊤ := fun h ↦
          hx (centralizer_eq_top_iff_subset.mp h (Set.mem_singleton x))
        rw [add_zero]
        exact (Nat.mul_le_mul_right _ (one_lt_index_of_ne_top hc)).trans_eq
          (centralizer {x}).index_mul_card
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, ← Fintype.card_subtype, smul_eq_mul, smul_eq_mul, sq]
      simp only [← Nat.card_eq_fintype_card]

/-- **The five-eighths bound.** In a finite nonabelian group, two independently and
uniformly chosen elements commute with probability at most $5/8$.

Source: [W. H. Gustafson, *What is the Probability that Two Group Elements Commute?*
(American Mathematical Monthly 80, 1973, pp. 1031–1034)][gustafson1973commute]. -/
public theorem commProb_le_five_eighths [Finite G] (hG : ¬ IsMulCommutative G) :
    commProb G ≤ 5 / 8 := by
  rw [commProb_def, div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr Nat.card_pos) 2) (by decide)]
  norm_cast
  linarith [twice_card_comm_le G, Nat.mul_le_mul_right (Nat.card G) (four_mul_card_center_le hG)]

private lemma card_centralizer_le_index_mul [Finite G] (H : Subgroup G) (x : G) :
    Nat.card (centralizer {x}) ≤ H.index * Nat.card {h : H // Commute (h : G) x} := by
  let K := centralizer {x}
  have hi : H.relIndex K ≤ H.index := by
    rw [← H.relIndex_top_right]
    exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact index_ne_zero_of_finite)
  have e : (H ⊓ K : Subgroup G) ≃ {h : H // Commute (h : G) x} :=
    ⟨fun y ↦ ⟨⟨y, y.property.1⟩, mem_centralizer_singleton_iff.mp y.property.2⟩,
     fun h ↦ ⟨h.val, h.val.property, mem_centralizer_singleton_iff.mpr h.property⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← H.relIndex_mul_card K, Nat.card_congr e]
  exact Nat.mul_le_mul_right _ hi

private lemma card_comm_le_index_sq_mul [Finite G] (H : Subgroup G) :
    Nat.card {p : G × G // Commute p.1 p.2} ≤
      H.index ^ 2 * Nat.card {p : H × H // Commute p.1 p.2} := by
  classical
  let _ := Fintype.ofFinite G
  -- Count the mixed pairs in G × H in the opposite order.
  have swap : (∑ x : G, Nat.card {h : H // Commute (h : G) x}) =
      ∑ h : H, Nat.card (centralizer {(h : G)}) := by
    rw [← Nat.card_sigma, ← Nat.card_sigma]
    exact Nat.card_congr
      ⟨fun ⟨x, h, p⟩ ↦ ⟨h, x, mem_centralizer_singleton_iff.mpr p.symm⟩,
       fun ⟨h, x, p⟩ ↦ ⟨x, h, (mem_centralizer_singleton_iff.mp p).symm⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [card_comm_eq_sum_card_centralizer, card_comm_eq_sum_card_centralizer, sq, mul_assoc]
  calc
    _ ≤ H.index * ∑ x : G, Nat.card {h : H // Commute (h : G) x} := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦ card_centralizer_le_index_mul H x
    _ ≤ _ := by
      rw [swap]
      apply Nat.mul_le_mul_left
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ ↦ (card_centralizer_le_index_mul H h).trans_eq ?_
      congr 1
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight fun y ↦ ?_
      rw [mem_centralizer_singleton_iff]
      exact (Subtype.ext_iff (a1 := y * h) (a2 := h * y)).symm

/-- **Subgroup monotonicity of commuting probability.** Let $H$ be any subgroup of a finite
group $G$. Two independent uniform elements of $G$ commute with probability at most that
for two independent uniform elements of $H$. This includes the trivial subgroup and $H=G$.

Source: [P. X. Gallagher, *The number of conjugacy classes in a finite group*
(Mathematische Zeitschrift 118, 1970, pp. 175–179)][gallagher1970classes],
in the class-count formulation. -/
public theorem Subgroup.commProb_le_subgroup [Finite G] (H : Subgroup G) :
    commProb G ≤ commProb H := by
  rw [commProb_def, commProb_def, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Nat.card_pos) 2),
    ← H.index_mul_card, Nat.cast_mul, mul_pow, mul_comm ((H.index : ℚ) ^ 2),
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Nat.card_pos.ne')),
    mul_comm]
  exact_mod_cast card_comm_le_index_sq_mul H

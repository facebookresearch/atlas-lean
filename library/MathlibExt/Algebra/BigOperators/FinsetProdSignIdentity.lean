/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs

/-!
# Sign identities for products over finsets

Let `A` be a commutative ring and `b : Finset (Fin n) → A` multiplicative in the sense
`b K = ∏_{i ∈ K} b {i}`, with `b {i} ^ 2 = -1` for every `i`. Then
`b K * b H = (-1) ^ |K ∩ H| * b (K Δ H)`: the factors indexed by `K ∩ H` appear twice and square
to `-1`, and the remaining ones are indexed by the symmetric difference.
-/

@[expose] public section

namespace Finset

/-- If `b K = ∏_{i ∈ K} b {i}` and each `b {i}` squares to `-1`, then
`b K * b H = (-1) ^ |K ∩ H| * b ((K \ H) ∪ (H \ K))`. -/
theorem mul_eq_neg_one_pow_card_inter_mul_symmDiff {A : Type*} [CommRing A] {n : ℕ}
    (b : Finset (Fin n) → A)
    (hprod : ∀ K, b K = K.prod (fun i => b {i}))
    (hsq : ∀ i, b {i} * b {i} = -1)
    (K H : Finset (Fin n)) :
    b K * b H =
      (-1 : A) ^ (K ∩ H).card * b ((K \ H) ∪ (H \ K)) := by
  classical
  have hKdis : Disjoint (K \ H) (K ∩ H) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_inter.mp hi₂).2
  have hHdis : Disjoint (H \ K) (K ∩ H) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_inter.mp hi₂).1
  have hDdis : Disjoint (K \ H) (H \ K) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_sdiff.mp hi₂).1
  have hKunion : (K \ H) ∪ (K ∩ H) = K := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hHunion : (H \ K) ∪ (K ∩ H) = H := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hKprod :
      K.prod (fun i => b {i}) =
        (K \ H).prod (fun i => b {i}) *
          (K ∩ H).prod (fun i => b {i}) := by
    rw [← Finset.prod_union hKdis, hKunion]
  have hHprod :
      H.prod (fun i => b {i}) =
        (H \ K).prod (fun i => b {i}) *
          (K ∩ H).prod (fun i => b {i}) := by
    rw [← Finset.prod_union hHdis, hHunion]
  have hDprod :
      ((K \ H) ∪ (H \ K)).prod (fun i => b {i}) =
        (K \ H).prod (fun i => b {i}) *
          (H \ K).prod (fun i => b {i}) := by
    rw [Finset.prod_union hDdis]
  have hIprod :
      (K ∩ H).prod (fun i => b {i}) *
          (K ∩ H).prod (fun i => b {i}) =
        (-1 : A) ^ (K ∩ H).card := by
    rw [← Finset.prod_mul_distrib]
    calc
      (K ∩ H).prod (fun i => b {i} * b {i}) =
          (K ∩ H).prod (fun _ => (-1 : A)) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact hsq i
      _ = (-1 : A) ^ (K ∩ H).card := by
            simp
  calc
    b K * b H =
        K.prod (fun i => b {i}) * H.prod (fun i => b {i}) := by
          rw [hprod K, hprod H]
    _ =
        ((K ∩ H).prod (fun i => b {i}) *
            (K ∩ H).prod (fun i => b {i})) *
          ((K \ H).prod (fun i => b {i}) *
            (H \ K).prod (fun i => b {i})) := by
          rw [hKprod, hHprod]
          ac_rfl
    _ =
        (-1 : A) ^ (K ∩ H).card *
          ((K \ H).prod (fun i => b {i}) *
            (H \ K).prod (fun i => b {i})) := by
          rw [hIprod]
    _ =
        (-1 : A) ^ (K ∩ H).card *
          ((K \ H) ∪ (H \ K)).prod (fun i => b {i}) := by
          rw [hDprod]
    _ =
        (-1 : A) ^ (K ∩ H).card * b ((K \ H) ∪ (H \ K)) := by
          rw [hprod ((K \ H) ∪ (H \ K))]

end Finset

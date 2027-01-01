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
  have hsplit (s t : Finset (Fin n)) :
      b s = (∏ i ∈ s \ t, b {i}) * (∏ i ∈ s ∩ t, b {i}) := by
    rw [hprod s, ← sdiff_inter_self_left s t, prod_sdiff inter_subset_left]
  have hDdis : Disjoint (K \ H) (H \ K) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_sdiff.mp hi₂).1
  have hIprod : (∏ i ∈ K ∩ H, b {i}) * (∏ i ∈ K ∩ H, b {i}) =
      (-1 : A) ^ (K ∩ H).card := by
    rw [← prod_mul_distrib]
    simp only [hsq, prod_const]
  rw [hsplit K H, hsplit H K, inter_comm H K, hprod ((K \ H) ∪ (H \ K)),
    prod_union hDdis, ← hIprod]
  ac_rfl

end Finset

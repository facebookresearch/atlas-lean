/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.DescentStep

/-!
# Realizing a small rational with separated denominators

For `t ≥ 10000` and `U` adequate through `100t`, descend from a cleared target in
`[1/2000,1/1000]`. The remainder is dyadic and small enough to finish above `t`.
Only powers of two occur in `(4t,100t]`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

/-- Suppose `t ≥ 10000` and `U` is a positive bound covering all odd primes through
`100t`. Every rational in `[1/2000,1/1000]` cleared by the modulus at `100t` for
height `height t U` is a sum of distinct reciprocals with denominators in
`(t,height t U]`. In `(4t,100t]` only powers of two occur. -/
theorem small_targets {t U : ℕ} (ht : 10000 ≤ t) (hU : Adequate (100 * t) U)
    {R : ℚ} (hlo : 1 / 2000 ≤ R) (hhi : R ≤ 1 / 1000)
    (hR : ∃ z : ℤ, (modulus (height t U) (100 * t) : ℚ) * R = z) :
    ∃ s : Finset ℕ, (∀ n ∈ s, t < n ∧ n ≤ height t U ∧
      (n ≤ 4 * t ∨ 100 * t < n ∨ ∃ j : ℕ, n = 2 ^ j)) ∧
      ∑ n ∈ s, (1 : ℚ) / n = R := by
  have hN := le_height t hU.1
  obtain ⟨a, ha, hz, hp, hh⟩ := odd_descent ht (modulus (height t U))
    (Pool t (height t U)) (modulus_pos _) (fun _ => modulus_dvd (Nat.le_succ _))
    (pool_unique _ _) (fun _ _ _ => filler hN) (fun _ hu hu' _ => correction hU hu hu')
    hlo hhi hR
  rw [modulus_one] at hz
  obtain ⟨b, hb, he⟩ := dyadic_finish (by omega) hp hh hz
  have hdis : Disjoint a b := by
    refine disjoint_left.mpr fun n hna hnb => ?_
    obtain ⟨u, hu, _, hn⟩ := ha n hna
    exact (pool_bounds hN hu hn).2.2.2 (hb n hnb).2.2
  refine ⟨a ∪ b, ?_, ?_⟩
  · intro n hn
    rcases mem_union.mp hn with h | h
    · obtain ⟨u, hu, _, hn⟩ := ha n h
      obtain ⟨hl, hh, hor, _⟩ := pool_bounds hN hu hn
      exact ⟨hl, hh, hor.imp_right Or.inl⟩
    · obtain ⟨hl, hh, hj⟩ := hb n h
      exact ⟨hl, hh.trans (Nat.pow_log_le_self _ (by omega)), Or.inr (Or.inr hj)⟩
  · rw [sum_union hdis, he, add_sub_cancel]

end MathlibExt.NumberTheory.EgyptianLeastStart

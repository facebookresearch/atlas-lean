/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.SieveDiscrepancy

open MathlibExt.NumberTheory.PrimeClusters Finset Filter

-- Translate up to the left endpoint of the support, including a nonunit class.
example : classSum 20 (1 : ZMod 3) (fun x ↦ primeWeight 20 (x + 5)) =
    primeProgression 20 (0 : ZMod 3) := by
  have he : (1 : ZMod 3) + (↑(5:ℕ) : ZMod 3) = 0 := by decide
  have h := classSum_primeWeight (N := 20) (u := 5) (by decide) (by decide) (1 : ZMod 3)
  rw [he] at h
  simpa using h

-- The omitted prime exceeds the fixed modulus, so a fixed subset below it is allowed.
example (k r : ℕ) : ∀ᶠ R : ℕ in atTop,
    (∑ u : Fin k → Fin r, profileWeight u) ^ 2 *
      (Real.exp (6 * (k : ℝ) * ∑ p ∈ ({5, 7} : Finset ℕ), 1 / (p : ℝ)) *
        ∑ q ∈ sieveModuli {5, 7} 12 R, (q.divisors.card : ℝ) ^ (8 * k) *
          primeError (R ^ 100 : ℕ) q) ≤ ((R ^ 100 : ℕ) : ℝ) / (12 : ℕ) := by
  filter_upwards [sieve_discrepancy k r 12 (by decide), eventually_ge_atTop 7] with R h hr
  obtain ⟨e,_,h12,hδ⟩ := h
  refine hδ {5,7} ?_ ?_ _ (Or.inr rfl)
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact Nat.mem_primesLE.mpr ⟨by omega, by decide⟩
  simp only [mem_insert, mem_singleton]
  omega

-- The shifted estimate applies in a fixed unit class, even without any auxiliary primes.
example : ∀ᶠ R : ℕ in atTop,
    let N := R ^ 100
    let w := clusterWeight ∅ R 2 1 (fun _ : Fin 1 ↦ 0)
    |classSum N (1 : ZMod 4) (fun x ↦ primeWeight N x * w x) -
      triangleMass N / (4 : ℕ).totient * profileMoment ∅ R 2 1 ({0} : Finset (Fin 1))| ≤
      N / (4 : ℝ) := by
  filter_upwards [cluster_counts 1 (by decide : 0 < 4) (fun _ : Fin 1 ↦ 0) 1] with R h
  obtain ⟨_,_,_,h⟩ := h
  have hs := (h ∅ (empty_subset _) (by simp) (by simp) 2).2 0 (by simp) (by simp)
  simpa only [add_zero, Nat.cast_zero, Nat.cast_ofNat] using hs

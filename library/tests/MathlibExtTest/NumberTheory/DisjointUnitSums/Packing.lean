/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DisjointUnitSums.AvailableMass
import MathlibExt.NumberTheory.DisjointUnitSums.GreedyPacking
import MathlibExt.NumberTheory.DisjointUnitSums.FactorialDigits

/-! # Packing from the available integers and filling a gap -/

open MathlibExt.NumberTheory.EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
  renaming unitFractionSum → weight
open MathlibExt.NumberTheory.DisjointUnitSums

example {N X Y k : ℕ} (R : Finset ℕ) (hn : 0 < N) (hy : 0 < Y)
    (hu : N < (Y + 1) ^ 2) (hv : N < (Y + 1) * (X + 1))
    (hw : (k : ℝ) + 3 * harmonic X + weight R * harmonic N ≤ harmonic N)
    {e : ℝ} (he : 0 ≤ e) (he' : e < 1) (hx : ∀ n : ℕ, X < n → (n : ℝ)⁻¹ ≤ e) :
    ∃ A : Fin k → Finset ℕ,
      (∀ i, A i ⊆ stock R X Y N ∧ 1 - e ≤ weight (A i) ∧ weight (A i) ≤ 1) ∧
      Pairwise fun i j => Disjoint (A i) (A j) := by
  have hk := le_of_add_le_add_right (le_of_add_le_add_right (hw.trans (stock_bound R hn hy hu hv)))
  simpa using pack he (sub_pos.mpr he') (sub_add_cancel (1 : ℝ) e).le hk
    (fun n h => hx n (mem_stock.mp h).2.1)

example {T τ : ℕ} {s : ℚ} (ht : 0 < τ) (hc : Clears T.factorial s)
    (hs : s ≤ 1) (hg : τ * (1 - s) < 1) :
    ∃ F : Finset ℕ, (∀ n ∈ F, τ ∣ n ∧ n ≤ τ * T.factorial) ∧ s + mass F = 1 := by
  obtain ⟨F, hf, he⟩ := fill_gap ht hc hs hg
  refine ⟨F, fun n hn => ?_, he⟩
  obtain ⟨d, _, hd, rfl⟩ := hf n hn
  exact ⟨dvd_mul_right _ _, Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _) hd)⟩

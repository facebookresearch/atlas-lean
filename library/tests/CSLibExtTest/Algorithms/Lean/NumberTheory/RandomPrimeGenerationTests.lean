/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.NumberTheory.RandomPrimeGeneration

/-!
# Tests for bounded random prime generation

At the three-bit threshold the two equally likely candidates are both prime, so any positive
trial budget returns a factor. A zero budget returns no factor and costs nothing.
-/

namespace Cslib.Algorithms.Lean.RandomPrimeGeneration

open scoped ENNReal

example (n : ℕ) : generate n 0 = PMF.pure ⟨none, 0⟩ := rfl

example (n : ℕ) : bases n 1 = PMF.pure [] := by simp [bases]

example : candidate 3 5 = (2 : ℝ≥0∞)⁻¹ ∧ candidate 3 7 = (2 : ℝ≥0∞)⁻¹ := by
  have atom (p : ℕ) : candidate 3 p = (if p = 5 then (2 : ℝ≥0∞)⁻¹ else 0) +
      (if p = 7 then (2 : ℝ≥0∞)⁻¹ else 0) := by
    rw [candidate, PMF.map_apply, tsum_fintype]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    change (∑ i : Fin 2, if p = 4 + 2 * i.val + 1 then (2 : ℝ≥0∞)⁻¹ else 0) = _
    rw [Fin.sum_univ_two]
    rfl
  norm_num [atom]

private theorem three_bit_output (k : ℕ) {r : TimeM ℕ (Option ℕ)}
    (hr : r ∈ (generate 3 (k + 1)).support) :
    r.ret = some 5 ∨ r.ret = some 7 := by
  rw [generate, PMF.mem_support_bind_iff] at hr
  obtain ⟨p, hp, hr⟩ := hr
  rw [candidate, PMF.mem_support_map_iff] at hp
  obtain ⟨i, _, hi⟩ := hp
  have hip : i.val < 2 := i.isLt
  change 4 + 2 * i.val + 1 = p at hi
  have hp' : p = 5 ∨ p = 7 := by omega
  have hprime : p.Prime := hp'.elim (fun h => h ▸ (by decide : Nat.Prime 5))
    (fun h => h ▸ (by decide : Nat.Prime 7))
  rw [PMF.mem_support_bind_iff] at hr
  obtain ⟨a, ha, hr⟩ := hr
  rw [bases, dite_eq_left hprime.one_lt, PMF.mem_support_map_iff] at ha
  obtain ⟨f, _, rfl⟩ := ha
  have hpass := MillerRabin.millerRabin_of_prime hprime (List.ofFn fun j => (f j).val + 1) (by
    intro b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    have := (f j).isLt
    omega)
  simp only [hpass, ↓reduceIte, PMF.mem_support_pure_iff] at hr
  simpa [hr] using hp'

-- Independent runs may choose the same prime; the raw modulus keeps its square.
example : some 25 ∈ (rsaModulus 3).support ∨ some 49 ∈ (rsaModulus 3).support := by
  obtain ⟨r, hr⟩ := (generate 3 (3 * 3 ^ 2)).support_nonempty
  have square (p : ℕ) (h : r.ret = some p) : some (p * p) ∈ (rsaModulus 3).support := by
    rw [rsaModulus, PMF.mem_support_map_iff]
    refine ⟨⟨some (p, p), r.time + r.time + 1⟩, ?_, rfl⟩
    rw [rsaFactors, PMF.mem_support_bind_iff]
    refine ⟨r, hr, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨r, hr, by simp [h]⟩
  exact (three_bit_output 26 hr).elim (fun h => Or.inl (square 5 h))
    (fun h => Or.inr (square 7 h))

end Cslib.Algorithms.Lean.RandomPrimeGeneration

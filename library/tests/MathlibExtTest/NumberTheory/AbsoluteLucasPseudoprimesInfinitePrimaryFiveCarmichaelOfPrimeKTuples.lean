/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples
import Mathlib.Order.Interval.Finset.Basic

/-!
# Arbitrarily large witnesses for all eight signatures

Under the stated prime k-tuples hypothesis, each of the eight ordered Jacobi signatures
has primary 5-Carmichael witnesses above every bound, with exactly three prime factors
counted with multiplicity.
-/

namespace MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples

open MetaMathlibExt

/-- Every ordered three-sign signature has primary 5-Carmichael witnesses exceeding
any prescribed bound, with exactly three prime factors counted with multiplicity. -/
public theorem all_signatures_gt
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite)
    (B : ℕ) :
    ∀ σ ∈ ([[1, 1, 1], [1, 1, -1], [1, -1, 1], [1, -1, -1],
      [-1, 1, 1], [-1, 1, -1], [-1, -1, 1], [-1, -1, -1]] : List (List ℤ)),
      ∃ n : ℕ, B < n ∧ IsPrimaryDCarmichael 5 n ∧
        n.primeFactorsList.map (fun p => jacobiSym 5 p) = σ ∧
        n.primeFactorsList.length = 3 := by
  intro σ hmem
  have hs : (∀ e ∈ σ, e = 1 ∨ e = -1) ∧ σ.length = 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨n, hn, hB⟩ :=
    (infinite_primary_fiveCarmichael_of_primeKTuples hk σ hs.1 hs.2).exists_gt B
  refine ⟨n, hB, hn.1, hn.2, ?_⟩
  simpa only [List.length_map, hs.2] using congrArg List.length hn.2

end MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples

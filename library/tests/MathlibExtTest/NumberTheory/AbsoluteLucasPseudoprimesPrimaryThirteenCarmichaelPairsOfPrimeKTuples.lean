/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the thirteen-Carmichael construction and its common forms with five

The concrete parameters zero and nineteen exercise both primary products, their ordered
Jacobi signs, and the secondary product. Infinitude gives arbitrarily large simultaneous
prime parameters. The common progression tests include both triples in isolation.

## References

* [Christian Ballot, *On Absolute Lucas Pseudoprimes* (Theorems 9 and 10)][ballot2026absolute].
-/

namespace MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples

open MetaMathlibExt

example
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) :
    IsPrimaryDCarmichael 13 15748561 ∧
    IsPrimaryDCarmichael 13 15786647 ∧
    (15748561 : ℕ).primeFactorsList.map (fun p => jacobiSym 13 p) = [-1, 1, -1] ∧
    (15786647 : ℕ).primeFactorsList.map (fun p => jacobiSym 13 p) = [-1, 1, 1] ∧
    IsSecondaryDCarmichael 13 13055557069 := by
  have h := (primaryThirteenCarmichael_pairs_of_primeKTuples hk).1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [Nat.reduceMul, Nat.reduceAdd] using h

example
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) :
    IsPrimaryDCarmichael 13 25506533881 ∧
    IsPrimaryDCarmichael 13 25511782679 ∧
    (25506533881 : ℕ).primeFactorsList.map (fun p => jacobiSym 13 p) = [-1, 1, -1] ∧
    (25511782679 : ℕ).primeFactorsList.map (fun p => jacobiSym 13 p) = [-1, 1, 1] ∧
    IsSecondaryDCarmichael 13 247949015857201 := by
  have h := (primaryThirteenCarmichael_pairs_of_primeKTuples hk).1 19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [Nat.reduceMul, Nat.reduceAdd] using h

example
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) (B : ℕ) :
    ∃ x : ℕ, B < x ∧
      (78 * x + 137).Prime ∧ (78 * x + 139).Prime ∧
      (468 * x + 827).Prime ∧ (468 * x + 829).Prime := by
  obtain ⟨x, hx, hBx⟩ := (primaryThirteenCarmichael_pairs_of_primeKTuples hk).2.exists_gt B
  exact ⟨x, hBx, hx⟩

/-! ## Common forms for five and thirteen -/

variable (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
  (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
  {x : ℕ | ∀ ab ∈ l,
    0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite)

include hk

-- At z = 5 only the first triple is prime, and at z = 19 only the second is.
example : ¬ Nat.Prime 12529 ∧ IsPrimaryDCarmichael 5 (2087 * 2089 * 12527) := by
  have h := (universal_fiveThirteen_forms hk).1 5 (by decide)
  exact ⟨by norm_num, (h.2.2.2 5 (by norm_num) (by norm_num)).1 (by norm_num)⟩

example : ¬ Nat.Prime 45287 ∧ IsPrimaryDCarmichael 13 (7547 * 7549 * 45289) := by
  have h := (universal_fiveThirteen_forms hk).1 13 (by decide)
  exact ⟨by norm_num, (h.2.2.2 19 (by norm_num) (by norm_num)).2.1 (by norm_num)⟩

example (D : ℤ) (hD : D ∈ ({5, 13} : Finset ℤ)) :
    IsSecondaryDCarmichael D 13055557069 ∧
      (13055557069 : ℕ).primeFactorsList.map (fun p => jacobiSym D p) = [-1, 1, -1, 1] := by
  have h := (universal_fiveThirteen_forms hk).1 D hD
  refine ⟨(h.2.2.2 0 (by norm_num) (by norm_num)).2.2 (by norm_num) (by norm_num), ?_⟩
  have hsig := (h.2.2.1.2.2 0 (by norm_num)).2
  simpa using hsig

end MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples

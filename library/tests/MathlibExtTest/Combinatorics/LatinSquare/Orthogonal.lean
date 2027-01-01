/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LatinSquare.Orthogonal
import MathlibExt.Combinatorics.LatinSquare.Mann

-- A repeated square is allowed at order one, but no two squares coexist at order two.
example : IsMOLS (fun (_ : Fin 2) (_ _ : Fin 1) => (0 : Fin 1)) := by
  constructor <;> intros <;>
    exact Finite.injective_iff_bijective.mp (fun _ _ _ => Subsingleton.elim _ _)

example (L : Fin 2 → Fin 2 → Fin 2 → Fin 2) : ¬ IsMOLS L := by
  intro h
  simpa using h.card_le

-- Mann's criterion applies without converting either the squares or the pair map.
example {n : ℕ} {L : Fin 2 → Fin n → Fin n → Fin n} (h : IsMOLS L) (j : Fin n) :
    Function.Bijective (fun i => L 0 i ((Equiv.ofBijective (L 1 i) (h.row 1 i)).symm j)) :=
  ((MetaMathlibExt.mann_product_criterion_for_orthogonal_latin_squares
    (L 0) (L 1) (h.row 0) (h.row 1)).mp (h.orthogonal (by decide))).2 j

-- At 12 the minimum is 3, not the smallest prime divisor 2.
example : ∃ L : Fin 2 → Fin 12 → Fin 12 → Fin 12, IsMOLS L := by
  have h := IsMOLS.macNeish (n := 12) (by decide)
  have hm : (12 : ℕ).primeFactors.inf' (Nat.nonempty_primeFactors.mpr (by decide))
      (fun p => p ^ (12 : ℕ).factorization p) = 3 := by
    have h₂ : (2 : ℕ) ^ 2 ≠ 0 := by decide
    have h₃ : (3 : ℕ) ≠ 0 := by decide
    simp only [show 12 = 2 ^ 2 * 3 by decide, Nat.primeFactors_mul h₂ h₃,
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_two, Nat.prime_three.primeFactors,
      Finset.singleton_union, Finset.inf'_insert (Finset.singleton_nonempty _),
      Finset.inf'_singleton, Nat.factorization_mul h₂ h₃, Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization, Finsupp.add_apply, Finsupp.single_apply]
    decide
  dsimp only at h
  rw [hm] at h
  exact h

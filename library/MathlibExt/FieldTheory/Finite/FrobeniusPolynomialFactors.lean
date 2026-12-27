/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension

/-!
# Monic irreducible factors of `X ^ p ^ n - X` over a prime field
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace FiniteField

/-- For a prime `p` and a positive natural number `n`, the monic irreducible factors of
`X ^ p ^ n - X` over `ZMod p` are exactly the monic irreducible polynomials whose degree
divides `n`. Each occurs once.

Source: [Keith Conrad, *Finite fields* (copy dated 21 September 2025; §2, paragraph after
Example 2.6, p. 4)][conrad2025finitefields] (not read; unverified). For occurrence once when the
degree divides `n`, see [J. S. Milne, *Fields and Galois Theory* (version 5.10, September 2022;
Chapter 4, Corollary 4.22, p. 54)][milne2022fields] (not read; unverified). -/
theorem nodup_normalizedFactors_X_pow_prime_pow_sub_X (p n : ℕ) [hp : Fact p.Prime]
    (hn : 0 < n) :
    letI : Field (ZMod p) := inferInstance
    let factors := normalizedFactors (X ^ p ^ n - X : (ZMod p)[X])
    factors.Nodup ∧ ∀ f : (ZMod p)[X],
      f ∈ factors ↔ Irreducible f ∧ f.Monic ∧ f.natDegree ∣ n := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    simpa only [Fintype.card_eq_nat_card] using GaloisField.card p n hn.ne'
  have hsplit := (FiniteField.isSplittingField_of_card_eq p n hcard).splits
  have hne := X_pow_sub_X_ne_zero (R := ZMod p) (Nat.one_lt_pow hn.ne' hp.out.one_lt)
  have hsep := (nodup_aroots_iff_of_splits hne hsplit).mp (by
    rw [aroots_def, Polynomial.map_sub, Polynomial.map_pow, map_X, ← hcard,
      FiniteField.roots_X_pow_card_sub_X]
    exact Finset.nodup _)
  refine ⟨(squarefree_iff_nodup_normalizedFactors hne).mp hsep.squarefree, fun f ↦ ?_⟩
  rw [Polynomial.mem_normalizedFactors_iff hne]
  refine and_congr_right fun hi ↦ and_congr Iff.rfl ?_
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using
    (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).symm

end FiniteField

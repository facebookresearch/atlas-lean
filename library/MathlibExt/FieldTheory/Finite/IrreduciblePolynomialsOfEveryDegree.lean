/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension

/-! # Irreducible polynomials of every positive degree over finite fields -/

public section

open Polynomial

namespace FiniteField

/-- Let $K$ be a finite field with $q$ elements and let $n$ be a positive integer. There is a
monic irreducible polynomial in $K[X]$ of degree $n$, and every such polynomial divides
$X^{q^n}-X$. The polynomial $X^{q^n}-X$ is separable. Every irreducible polynomial in $K[X]$
is separable, whether or not it is monic.

Source: Keith Conrad, *Finite fields*, expository notes (copy dated 21 September 2025),
Theorem 5.1, p. 10 (not read; unverified). -/
theorem irreducible_polynomials_of_every_degree (K : Type*) [Field K] [Finite K] (n : ℕ)
    (hn : 0 < n) :
    (∃ f : K[X], f.Monic ∧ Irreducible f ∧ f.natDegree = n) ∧
    (∀ f : K[X], f.Monic → Irreducible f → f.natDegree = n → f ∣ X ^ (Nat.card K ^ n) - X) ∧
    (X ^ (Nat.card K ^ n) - X : K[X]).Separable ∧
    (∀ f : K[X], Irreducible f → f.Separable) := by
  obtain ⟨p, _⟩ := CharP.exists K
  let : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let : NeZero n := ⟨hn.ne'⟩
  let := ZMod.algebra K p
  let L := FiniteField.Extension K p n
  have hq := FiniteField.pow_finrank_eq_natCard p K
  have hLcard : Nat.card L = Nat.card K ^ n := by
    calc
      Nat.card L = p ^ (Module.finrank (ZMod p) K * n) :=
        GaloisField.card p _ (mul_ne_zero Module.finrank_pos.ne' hn.ne')
      _ = Nat.card K ^ n := by rw [pow_mul, hq]
  have hLdeg : Module.finrank K L = n := by
    apply Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card K)
    exact (Module.natCard_eq_pow_finrank (K := K) (V := L)).symm.trans hLcard
  obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_top K L
  have haInt : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hdiv (f : K[X]) (hf : Irreducible f) : f ∣ X ^ (Nat.card K ^ f.natDegree) - X :=
    hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
  have hsep (m : ℕ) (hm : 0 < m) : (X ^ (Nat.card K ^ m) - X : K[X]).Separable := by
    apply galois_poly_separable p
    rw [← hq, ← pow_mul]
    exact dvd_pow_self p (mul_ne_zero Module.finrank_pos.ne' hm.ne')
  refine ⟨⟨minpoly K a, minpoly.monic haInt, minpoly.irreducible haInt,
    ((Field.primitive_element_iff_minpoly_natDegree_eq K a).mp ha).trans hLdeg⟩,
    ?_, hsep n hn, fun f hf ↦ (hsep f.natDegree hf.natDegree_pos).of_dvd (hdiv f hf)⟩
  intro f _ hf hdeg
  simpa only [hdeg] using hdiv f hf

end FiniteField

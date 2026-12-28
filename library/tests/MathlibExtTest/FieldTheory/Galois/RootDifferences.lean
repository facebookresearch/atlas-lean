/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.RootDifferences
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! Tests for `MathlibExt.FieldTheory.algEquiv_prod_sub_eq_sign_smul` and
`MathlibExt.FieldTheory.algEquiv_prod_sub_eq_sign_smul_of_apply_eq`.

* The page's setting: for a monic separable $f \in F[X]$, an element $\sigma$ of its Galois group
  `Polynomial.Gal f`, acting on the splitting field, and an enumeration $r$ of the roots of $f$ on
  which $\sigma$ induces $\pi$, the product of root differences changes by $\operatorname{sgn}(\pi)$
  and its square is fixed.
* An automorphism exchanging two elements $a$ and $b$ sends $a - b$ to $-(a - b)$.
* The identity automorphism with the identity permutation fixes the product. -/

open Polynomial MathlibExt.FieldTheory

namespace MathlibExtTest.FieldTheory.Galois.RootDifferences

-- The page's setting: `σ` in the Galois group of `f`, `r` an enumeration of the roots of `f`.
example {F : Type} [Field F] (f : F[X]) (hmonic : f.Monic) (hsep : f.Separable)
    (r : Fin f.natDegree → f.SplittingField) (hr : Function.Injective r)
    (hroots : Set.range r = f.rootSet f.SplittingField) (σ : f.Gal)
    (π : Equiv.Perm (Fin f.natDegree)) (hπ : ∀ i, σ (r i) = r (π i)) :
    σ (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
        Equiv.Perm.sign π • ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) ∧
      σ ((∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) ^ 2) =
        (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) ^ 2 :=
  algEquiv_prod_sub_eq_sign_smul hmonic hsep r hr hroots σ π hπ

-- An automorphism exchanging `a` and `b` sends `a - b` to `-(a - b)`.
example {F S : Type} [Field F] [Field S] [Algebra F S] (σ : S ≃ₐ[F] S) (a b : S)
    (ha : σ a = b) (hb : σ b = a) : σ (a - b) = -(a - b) := by
  have h := (algEquiv_prod_sub_eq_sign_smul_of_apply_eq ![a, b] σ (Equiv.swap 0 1) (by
    intro i
    fin_cases i
    · simpa using ha
    · simpa using hb)).1
  have hprod : (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (![a, b] i - ![a, b] j)) = a - b := by
    rw [Fin.prod_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    simp [h0, h1]
  rw [hprod, Equiv.Perm.sign_swap (by decide), Units.neg_smul, one_smul] at h
  exact h

-- The identity automorphism with the identity permutation fixes the product.
example {F S : Type} [Field F] [Field S] [Algebra F S] {n : ℕ} (r : Fin n → S) :
    (AlgEquiv.refl : S ≃ₐ[F] S) (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) := by
  have h := (algEquiv_prod_sub_eq_sign_smul_of_apply_eq r (AlgEquiv.refl : S ≃ₐ[F] S) 1
    (fun i => rfl)).1
  rwa [Equiv.Perm.sign_one, one_smul] at h

end MathlibExtTest.FieldTheory.Galois.RootDifferences

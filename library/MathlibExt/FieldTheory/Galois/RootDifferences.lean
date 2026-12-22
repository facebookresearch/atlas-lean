/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.FieldTheory.Separable
import Mathlib.Data.Int.Order.Units

/-!
# Galois automorphisms and the product of root differences

Let $f \in F[X]$ be monic and separable of degree $n$ over a field $F$, let $S$ be a splitting
field of $f$, let $r_0, \dots, r_{n-1}$ be the roots of $f$ in $S$ in some order, indexed from $0$,
and put $v = \prod_{i < j} (r_i - r_j)$ and $D = v^2$. If $\sigma$ in the Galois group of $S$ over
$F$ induces the permutation $\pi$ on the ordered roots, then
$\sigma(v) = \operatorname{sgn}(\pi) \, v$ and $\sigma(D) = D$.

The identity holds more generally: for any elements $r_0, \dots, r_{n-1}$ of a field $S$ that is an
algebra over $F$, and any automorphism $\sigma$ of $S$ fixing $F$ with $\sigma(r_i) = r_{\pi(i)}$
for every $i$.

## Main statements

* `MathlibExt.FieldTheory.algEquiv_prod_sub_eq_sign_smul`: for the roots of a monic separable
  polynomial in a splitting field and $\sigma$ in the Galois group inducing $\pi$ on them,
  $\sigma(v) = \operatorname{sgn}(\pi) \, v$ and $\sigma(D) = D$.
* `MathlibExt.FieldTheory.algEquiv_prod_sub_eq_sign_smul_of_apply_eq`: the same for any elements
  $r_i$ and any automorphism fixing $F$ with $\sigma(r_i) = r_{\pi(i)}$.

## Implementation notes

The product $v$ is written as `∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)`, the product over the pairs
$i < j$ of indices in `Fin n`. The automorphisms of $S$ fixing $F$ are the `F`-algebra equivalences
`S ≃ₐ[F] S`; for a splitting field $S$ of a separable polynomial they form the Galois group of $S$
over $F$, and Mathlib's `Polynomial.Gal f` is this group for `f.SplittingField`. The roots in order
are an injective map `r : Fin f.natDegree → S` whose range is the set of roots of $f$ in $S$. The
sign `Equiv.Perm.sign π` is the unit $\pm 1$ of $\mathbb{Z}$, acting on $S$ by multiplication by
$\pm 1$.

The theorem in the page's setting does not use that $f$ is monic or separable, that $S$ is a
splitting field, or that the $r_i$ are the roots of $f$: it is the general theorem applied to the
roots, and those hypotheses are kept, unused, from the page.

## References

* [J. S. Milne, *Fields and Galois Theory* (Chapter 4, Proposition 4.1(a)–(b),
  p. 47)][milne2022fields] (not read; unverified)
-/

@[expose] public section

open Polynomial

namespace MathlibExt.FieldTheory

/-- **Automorphisms permuting finitely many elements and the product of their differences.** Let
$S$ be a field that is an algebra over a field $F$, let $n$ be a natural number, and let
$r_0, \dots, r_{n-1}$ be elements of $S$, indexed from $0$. Put $v = \prod_{i < j} (r_i - r_j)$,
the product over all pairs of indices $i < j$. Let $\sigma$ be an automorphism of $S$ that fixes
$F$, and let $\pi$ be a permutation of $\{0, \dots, n - 1\}$ with $\sigma(r_i) = r_{\pi(i)}$ for
every $i$. Then $\sigma(v) = \operatorname{sgn}(\pi) \, v$ and $\sigma(v^2) = v^2$.

Source: derived here. It applies `Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod`, with `map_prod`,
`map_sub`, `map_pow`, `Units.smul_def`, `zsmul_eq_mul` and `Int.units_sq`, and the routine rewrites
`mul_pow`, `Int.cast_pow`, `Units.val_pow_eq_pow_val`, `Units.val_one`, `Int.cast_one` and
`one_mul`. -/
theorem algEquiv_prod_sub_eq_sign_smul_of_apply_eq {F S : Type*} [Field F] [Field S]
    [Algebra F S] {n : ℕ} (r : Fin n → S) (σ : S ≃ₐ[F] S) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, σ (r i) = r (π i)) :
    σ (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
        Equiv.Perm.sign π • ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) ∧
      σ ((∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) ^ 2) =
        (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) ^ 2 := by
  have h1 : σ (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
      Equiv.Perm.sign π • ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) := by
    simp only [map_prod, map_sub, hπ]
    rw [Units.smul_def, zsmul_eq_mul]
    exact π.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j => r i - r j) (fun i j => by ring)
  refine ⟨h1, ?_⟩
  rw [map_pow, h1, Units.smul_def, zsmul_eq_mul, mul_pow, ← Int.cast_pow,
    ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one, one_mul]

/-- **Galois automorphisms and the product of root differences.** Let $f \in F[X]$ be monic and
separable of degree $n$ over a field $F$, and let $S$ be a splitting field of $f$ over $F$. Order
the roots of $f$ in $S$ as $r_0, \dots, r_{n-1}$, indexed from $0$, and put
$v = \prod_{i < j} (r_i - r_j)$ and $D = v^2$. Let $\sigma$ be in the Galois group of $S$ over $F$,
that is an automorphism of $S$ fixing $F$, and suppose that $\sigma$ induces the permutation $\pi$
on the ordered roots: $\sigma(r_i) = r_{\pi(i)}$ for every $i$. Then
$\sigma(v) = \operatorname{sgn}(\pi) \, v$ and $\sigma(D) = D$.

The conclusion holds without the hypotheses that $f$ is monic and separable, that $S$ is a splitting
field of $f$ and that $r_0, \dots, r_{n-1}$ are the roots of $f$: it holds for any elements of $S$
and any automorphism of $S$ fixing $F$ that permutes them.

Source: [J. S. Milne, *Fields and Galois Theory* (Chapter 4, Proposition 4.1(a)–(b),
p. 47)][milne2022fields] (not read; unverified). It is
`MathlibExt.FieldTheory.algEquiv_prod_sub_eq_sign_smul_of_apply_eq` applied to the roots. -/
theorem algEquiv_prod_sub_eq_sign_smul {F S : Type*} [Field F] [Field S] [Algebra F S]
    {f : F[X]} (_hmonic : f.Monic) (_hsep : f.Separable) [_hS : f.IsSplittingField F S]
    (r : Fin f.natDegree → S) (_hr : Function.Injective r) (_hroots : Set.range r = f.rootSet S)
    (σ : S ≃ₐ[F] S) (π : Equiv.Perm (Fin f.natDegree)) (hπ : ∀ i, σ (r i) = r (π i)) :
    σ (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
        Equiv.Perm.sign π • ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) ∧
      σ ((∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) ^ 2) =
        (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) ^ 2 :=
  algEquiv_prod_sub_eq_sign_smul_of_apply_eq r σ π hπ

end MathlibExt.FieldTheory

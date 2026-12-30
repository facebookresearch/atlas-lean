/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Skew Laurent polynomials

The exponent group is the multiplicative copy of the integers. The action on coefficients
is local to `TwistedLaurent.rules`, so different automorphisms can act on the same field.
-/

@[expose] public section

noncomputable section

open Multiplicative SkewMonoidAlgebra

namespace TwistedLaurent

/-- The carrier of skew Laurent polynomials with coefficients in `K`, namely the
`SkewMonoidAlgebra` of the integer exponent group. Only a zero in `K` is needed to
specify the finitely supported coefficient functions. -/
abbrev S (K : Type*) [Zero K] := SkewMonoidAlgebra K (Multiplicative ℤ)

/-- For an additive monoid `K`, the monomial $a X^i$ is `SkewMonoidAlgebra.single` at
integer exponent $i$ with coefficient $a$ on the left. -/
def term {K : Type*} [AddMonoid K] (i : ℤ) (a : K) : S K := single (ofAdd i) a

/-- Over an additive monoid with one, the variable is the monomial `term 1 1`. -/
def X {K : Type*} [AddMonoidWithOne K] : S K := term 1 1

/-- Over an additive monoid with one, `Y` is `term (-1) 1`, with exponent $-1$. -/
def Y {K : Type*} [AddMonoidWithOne K] : S K := term (-1) 1

/-- **Skew Laurent polynomials with an invertible variable.** Let $K$ be a field and
$\sigma$ an automorphism of finite order. In `S K` let the integer $i$ act on coefficients
as $\sigma^i$. Each polynomial is the finite sum of its terms, and addition is coefficientwise.
The monomial product and the factorization with the coefficient on the left are derived here:
$(aX^i)(bX^j) = (a\sigma^i(b))X^{i+j}$ and $aX^i = (aX^0)(1X^i)$ for all integers $i,j$.
The variable $X$ and the monomial $Y$ of degree $-1$ are mutual inverses, with
$Xa = \sigma(a)X$ and $Ya = \sigma^{-1}(a)Y$ for every $a \in K$ embedded as `term 0 a`.

The hypothesis `_hσ` retains the finite-order setting of the definition. The proof does
not use this hypothesis, and the exponents are not reduced modulo the order of $\sigma$.

Source: Xavier Caruso,
[*A theory of residues for skew rational functions*](https://doi.org/10.5802/jep.169),
*Journal de l’École polytechnique — Mathématiques* 8 (2021), 1159–1192, §1, p. 1161,
equations (3)–(4), in the standing finite-order setting (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (MulSemiringAction.compHom, zpowersHom,
SkewMonoidAlgebra.instRing, SkewMonoidAlgebra.sum_coeff_single, SkewMonoidAlgebra.coeff_add,
SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_one_one and
RingAut.inv_apply)][mathlib-v4-36-0]. -/
theorem rules {K : Type*} [Field K] (σ : RingAut K) (_hσ : IsOfFinOrder σ) :
    letI := MulSemiringAction.compHom K (zpowersHom (RingAut K) σ)
    (∀ p : S K, p = ∑ i ∈ p.coeff.support, term i.toAdd (p.coeff i)) ∧
    (∀ p q : S K, ∀ i, (p + q).coeff i = p.coeff i + q.coeff i) ∧
    (∀ (i j : ℤ) (a b : K), term i a * term j b = term (i + j) (a * (σ ^ i) b)) ∧
    (∀ i : ℤ, ∀ a : K, term i a = term 0 a * term i 1) ∧
    (X * Y : S K) = 1 ∧ (Y * X : S K) = 1 ∧
    (∀ a : K, X * term 0 a = term 0 (σ a) * X) ∧
    (∀ a : K, Y * term 0 a = term 0 (σ.symm a) * Y) := by
  let : MulSemiringAction (Multiplicative ℤ) K :=
    MulSemiringAction.compHom K (zpowersHom (RingAut K) σ)
  have mul (i j : ℤ) (a b : K) : term i a * term j b = term (i + j) (a * (σ ^ i) b) :=
    single_mul_single
  have left (i : ℤ) (a : K) : term i a = term 0 a * term i 1 := by
    rw [mul]
    simp
  have unit : term 0 (1 : K) = 1 := single_one_one
  refine ⟨fun p => (sum_coeff_single p).symm, ?_, mul, left, ?_, ?_, ?_, ?_⟩
  · intro p q i
    rw [coeff_add, Finsupp.add_apply]
  · unfold X Y
    rw [mul]
    simpa using unit
  · unfold Y X
    rw [mul]
    simpa using unit
  · intro a
    unfold X
    rw [mul, ← left]
    simp
  · intro a
    unfold Y
    rw [mul, ← left]
    simp [RingAut.inv_apply]

end TwistedLaurent

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# F-finite rings

Let `p` be a prime number and `R` a commutative ring with `(p : R) = 0`. The map `x ↦ x ^ p` is
then a ring endomorphism of `R`, its Frobenius morphism. The ring `R` is F-finite (`IsFFinite`)
when this morphism is finite (`RingHom.Finite`): `R` is a finitely generated module over itself
through the Frobenius morphism.

The hypothesis `(p : R) = 0` admits the zero ring. Mathlib's `frobenius R p` asks for
`ExpChar R p`, which for a prime `p` excludes the zero ring, so the Frobenius morphism is built
here from `(p : R) = 0` directly; when `CharP R p` holds it is `frobenius R p`.

## References

* [M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*
  (§2, standing notation, p. 3)][blickle2007fthresholds]
-/

@[expose] public section

/-- **F-finite ring.** Let $p$ be a prime number and $R$ a commutative ring with $p \cdot 1 = 0$
in $R$, and let $F \colon R \to R$, $F(x) = x^p$, be its Frobenius morphism. The ring $R$ is
$F$-finite if $R$ is a finitely generated module over itself through $F$. The convention
$p \cdot 1 = 0$ here allows the zero ring.

Source: [M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*
(arXiv v2, §2, standing notation, p. 3)][blickle2007fthresholds] for finiteness of Frobenius.
Published as [Michigan Math. J. 57 (2008), 43–61][blickle2008fthresholds] (not read; unverified). -/
def IsFFinite (R : Type*) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (h : (p : R) = 0) : Prop :=
  RingHom.Finite
    { toFun := fun x : R => x ^ p
      map_one' := one_pow p
      map_mul' := fun x y => mul_pow x y p
      map_zero' := zero_pow hp.out.ne_zero
      map_add' := fun x y => by
        change (x + y) ^ p = x ^ p + y ^ p
        nontriviality R
        have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 h
        exact add_pow_char .. }

end

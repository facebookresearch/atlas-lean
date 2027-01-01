/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.Defs
public import MathlibExt.Algebra.OreExtension

public section

namespace WantedExt.Algebra.MonicGreatestCommonRightDivisorWanted

open Classical in
/-- **Monic greatest common right divisor of skew polynomials.** Let $K$ be a field,
let $\sigma$ be an automorphism of $K$, and write $A=K[X;\sigma]$ with coefficients on
the left, so that $Xa=\sigma(a)X$ for $a\in K$. Write $a\mid_r b$ if $b=wa$ for some
$w\in A$. The degree of a nonzero polynomial is the largest exponent with nonzero
coefficient, and $\deg 0=-\infty$. A polynomial is monic if it is nonzero and its
coefficient at its degree is $1$.

For $f,g\in A$ not both zero, the predicate that $d\in A$ is a monic greatest common
right divisor of $f$ and $g$ holds exactly when $d$ is monic, $d\mid_r f$, $d\mid_r g$,
and $h\mid_r d$ for every $h\in A$ satisfying both $h\mid_r f$ and $h\mid_r g$.

Source: H. Gluesing-Luerssen, “Introduction to Skew-Polynomial Rings and Skew-Cyclic
Codes,” in *Concise Encyclopedia of Coding Theory* (2021); locations in
arXiv:1902.03516v2, §2: Definitions 2.1 and 2.6 and Theorem 2.8(b). -/
def_wanted monicGreatestCommonRightDivisorPredicate {K : Type*} [Field K] (σ : K ≃+* K)
    (f g : OreExtension K σ.toRingHom 0) (_hfg : f ≠ 0 ∨ g ≠ 0) :
    let A := OreExtension K σ.toRingHom 0
    let rightDvd (a b : A) : Prop := ∃ w : A, b = w * a
    let degree (p : A) : WithBot ℕ :=
      if p = 0 then ⊥ else ↑(OreExtension.natDegree (σ := σ.toRingHom) (δ := 0) p)
    { P : A → Prop //
      ∀ d : A, P d ↔
        (∃ n : ℕ, degree d = (n : WithBot ℕ) ∧ d n = 1) ∧
        rightDvd d f ∧ rightDvd d g ∧
        ∀ h : A, rightDvd h f → rightDvd h g → rightDvd h d }

end WantedExt.Algebra.MonicGreatestCommonRightDivisorWanted

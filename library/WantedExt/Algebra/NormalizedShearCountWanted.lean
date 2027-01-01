/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import MathlibExt.Data.Fintype.PiFinsetOn

public section

namespace WantedExt.Algebra.NormalizedShearCountWanted

/-- **Counting normalized shears of prescribed degree.** Let $q=p^n$ with $p$ prime and
$n\ge 1$, and let $d\ge 2$ be an integer. There are $(q-1)q^{d-2}$ distinct
$\mathbb F_q$-algebra automorphisms of $\mathbb F_q[x,y]$ that send $x$ to $x+h(y)$
and fix $y$ for some $h\in y^2\mathbb F_q[y]$ of degree $d$. The assumption $n\ne 0$
is a hypothesis of the count; the statement's terms do not refer to the instance.

Source: Vesselin Drensky and Jie-Tai Yu, *Automorphisms of polynomial algebras and
Dirichlet series*, arXiv:0806.0681v2 (2008), Proposition 1.2 and Theorem 2.1(i). -/
theorem_wanted card_normalizedShears_of_degree
    (p n : ℕ) [Fact p.Prime] [_hn : NeZero n] (d : ℕ) (hd : 2 ≤ d) :
    let q := p ^ n
    let K := GaloisField p n
    let A := MvPolynomial (Fin 2) K
    let x : A := MvPolynomial.X (0 : Fin 2)
    let y : A := MvPolynomial.X (1 : Fin 2)
    Nat.card { σ : A ≃ₐ[K] A //
      ∃ h : Polynomial K,
        (Polynomial.X : Polynomial K) ^ 2 ∣ h ∧
        h.natDegree = d ∧
        σ x = x + Polynomial.eval₂ MvPolynomial.C y h ∧
        σ y = y } = (q - 1) * q ^ (d - 2)

end WantedExt.Algebra.NormalizedShearCountWanted

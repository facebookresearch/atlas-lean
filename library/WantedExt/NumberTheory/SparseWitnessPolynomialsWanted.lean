/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Pi

public section

namespace WantedExt.NumberTheory.SparseWitnessPolynomialsWanted

open scoped BigOperators

/-- **Sparse witness polynomials for Diophantine representations.**
For positive integers $\delta,\lambda$, write $z=(a,h_1,\ldots,h_\delta)$.
For a tuple $\alpha$ of nonnegative integers, put
$|\alpha|=\sum_{j=0}^{\delta}\alpha_j$,
$z^\alpha=\prod_{j=0}^{\delta}z_j^{\alpha_j}$, and
$N(\alpha)=\sum_{j=0}^{\delta}\alpha_j(\lambda+1)^j$.
For $|\alpha|\le\lambda$, let $\kappa_\alpha$ be the coefficient of $z^\alpha$
in $(1+\sum_{j=0}^{\delta}z_j)^\lambda$.

Given an integer $\rho_\alpha$ for each such $\alpha$, put
$\nu=\lambda(\lambda+1)^\delta$. The data consist of the polynomials
$B(h,k)=\sum_{j=1}^{\delta}h_j k^{(\lambda+1)^j}$,
$R(a,h)=\sum_{|\alpha|\le\lambda}\rho_\alpha\kappa_\alpha z^\alpha$,
$V(k)=\sum_{|\alpha|\le\lambda}\rho_\alpha k^{\nu-N(\alpha)}$,
and, for each nonnegative integer $i$, the coefficient $T_i(a,h)$ of $k^i$
in $V(k)(1+ak+B(h,k))^\lambda$. All polynomials are over the integers.

Source: Yu. V. Matiyasevich and J. Robinson, *Two universal 3-quantifier
representations of recursively enumerable sets* (1974), arXiv:0802.1052v1,
§§1 and 3, equations (5)–(9). -/
def_wanted sparseWitnessPolynomials (δ lam : ℕ) (_hδ : 0 < δ) (_hlam : 0 < lam) :
    let J := Fin (δ + 1)
    let I := {α : J → Fin (lam + 1) // (∑ j : J, (α j).val) ≤ lam}
    let A := MvPolynomial J ℤ
    let z : J → A := MvPolynomial.X
    let k : Polynomial A := Polynomial.X
    let N (α : J → ℕ) : ℕ := ∑ j : J, α j * (lam + 1) ^ j.val
    let e (α : I) : J →₀ ℕ := ∑ j : J, Finsupp.single j (α.val j).val
    let κ (α : I) : ℤ := ((1 + ∑ j : J, z j) ^ lam).coeff (e α)
    let ν := lam * (lam + 1) ^ δ
    (ρ : I → ℤ) →
      {p : Polynomial A × A × Polynomial ℤ × (ℕ → A) //
        let (b, r, v, t) := p
        b = (∑ j : Fin δ, Polynomial.C (z j.succ) * k ^ ((lam + 1) ^ (j.val + 1))) ∧
        r = (∑ α : I, MvPolynomial.monomial (e α) (ρ α * κ α)) ∧
        v = (∑ α : I, Polynomial.C (ρ α) *
          Polynomial.X ^ (ν - N (fun j => (α.val j).val))) ∧
        ∀ i : ℕ, t i =
          ((Polynomial.map (MvPolynomial.C : ℤ →+* A) v) *
            (1 + Polynomial.C (z 0) * k + b) ^ lam).coeff i}

end WantedExt.NumberTheory.SparseWitnessPolynomialsWanted

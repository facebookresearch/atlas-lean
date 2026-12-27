/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Von Neumann–Wigner codimension count for eigenvalue degeneracies -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open scoped ContDiff

open Classical in
/-- **Von Neumann–Wigner codimension count, real symmetric matrices.** As stated by von Neumann and
Wigner (1929, reprint p. 294) and, for general strata, by Arnold (1989, Appendix 10), the target
statement to prove here: let $n\ge2$, identify the real symmetric $n\times n$ matrices with their
entries $(a_{ij})_{i\le j}$, a real vector space of dimension $n(n+1)/2$ with the supremum norm, and
let $\Sigma$ be the set of those with a repeated eigenvalue. For a matrix, its multiplicity pattern
is the multiset of the multiplicities of the distinct roots of its characteristic polynomial, and
the stratum $S_\kappa$ is the set of matrices with pattern $\kappa$. Then:

* $\Sigma$ is the zero set of a real polynomial in the entries, and is closed;
* there are finitely many multisets $\kappa$ of positive integers with sum $n$, and $\Sigma$ is the
  union of the strata $S_\kappa$ over those $\kappa$ that contain an entry at least $2$;
* for every multiset $\kappa$ of positive integers with sum $n$, $S_\kappa$ is an embedded
  $C^\infty$ submanifold of codimension $\sum_{k\in\kappa}\big(k(k+1)/2-1\big)$ (natural-number
  arithmetic, exact here);
* the generic stratum, of pattern $\{2,1,\dots,1\}$, is an embedded $C^\infty$ submanifold of
  codimension $2$, is contained in $\Sigma$, is the intersection of $\Sigma$ with an open set, and
  is dense in $\Sigma$.

Source: P. Breiding, K. Kozhasov and A. Lerario, *On the Geometry of the Set of Symmetric Matrices
with Repeated Eigenvalues*, Arnold Mathematical Journal 4 (2018), §1, p. 424, for the discriminant,
a polynomial in the entries that is a sum of squares of real polynomials and vanishes exactly on the
real symmetric matrices with a repeated eigenvalue, a set of codimension $2$ whose smooth points are
the matrices with exactly two repeated eigenvalues, and §1.2, p. 427, for the stratification by the
multiplicities of the eigenvalues, crediting B. Shapiro and A. Vainshtein (1995, Lemma 1), and the
codimension $\sum_i w_i(i-1)(i+2)/2$ of the stratum with $w_i$ eigenvalues of multiplicity $i$,
crediting V. I. Arnold (1972, Lemma 1.1), <https://doi.org/10.1007/s40598-018-0095-0>;
J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen Prozessen*,
Physikalische Zeitschrift 30 (1929), reprinted in *The Collected Works of Eugene Paul Wigner*,
Springer (1993), p. 294 (not read; unverified), <https://doi.org/10.1007/978-3-662-02781-3_20>;
V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics
60, Springer (1989), Appendix 10 (not read; unverified),
<https://doi.org/10.1007/978-1-4757-2063-1>. -/
public theorem_wanted realDegenerateSet_codimension (n : ℕ) (hn : 2 ≤ n) :
    let D : Set (SymCoords n) := {a | HasRepeatedEigenvalue (symMatrixOfCoords a)}
    let pattern : SymCoords n → Multiset ℕ := fun a =>
      (symMatrixOfCoords a).charpoly.roots.toFinset.val.map
        fun μ => (symMatrixOfCoords a).charpoly.roots.count μ
    let stratum : Multiset ℕ → Set (SymCoords n) := fun κ => {a | pattern a = κ}
    let generic : Multiset ℕ := 2 ::ₘ Multiset.replicate (n - 2) 1
    (∃ P : MvPolynomial {p : Fin n × Fin n // p.1 ≤ p.2} ℝ,
      D = {a | MvPolynomial.eval a P = 0}) ∧
    IsClosed D ∧
    {κ : Multiset ℕ | κ.sum = n ∧ 0 ∉ κ}.Finite ∧
    (D = ⋃ (κ : Multiset ℕ) (_ : κ.sum = n ∧ 0 ∉ κ ∧ ∃ k ∈ κ, 2 ≤ k), stratum κ) ∧
    (∀ κ : Multiset ℕ, κ.sum = n → 0 ∉ κ →
      IsEmbeddedSubmanifoldOfCodim ∞ (stratum κ) (κ.map fun k => k * (k + 1) / 2 - 1).sum) ∧
    IsEmbeddedSubmanifoldOfCodim ∞ (stratum generic) 2 ∧
    stratum generic ⊆ D ∧
    (∃ O : Set (SymCoords n), IsOpen O ∧ stratum generic = O ∩ D) ∧
    D ⊆ closure (stratum generic)

open Classical in
/-- **Von Neumann–Wigner codimension count, complex Hermitian matrices.** As stated by von Neumann
and Wigner (1929, reprint p. 294) and, for general strata, by Arnold (1989, Appendix 10), the target
statement to prove here: let $n\ge2$, identify the complex Hermitian $n\times n$ matrices with their
real diagonal entries and their complex entries above the diagonal (the entries below are the
complex conjugates), a real vector space of dimension $n^2$ with the supremum norm, and let $\Sigma$
be the set of those with a repeated eigenvalue. With multiplicity patterns and strata $S_\kappa$ as
in the real case:

* $\Sigma$ is the zero set of a real polynomial in the real coordinates (the diagonal entries and
  the real and imaginary parts of the entries above the diagonal), and is closed;
* there are finitely many multisets $\kappa$ of positive integers with sum $n$, and $\Sigma$ is the
  union of the strata $S_\kappa$ over those $\kappa$ that contain an entry at least $2$;
* for every multiset $\kappa$ of positive integers with sum $n$, $S_\kappa$ is an embedded
  $C^\infty$ submanifold of codimension $\sum_{k\in\kappa}(k^2-1)$;
* the generic stratum, of pattern $\{2,1,\dots,1\}$, is an embedded $C^\infty$ submanifold of
  codimension $3$, is contained in $\Sigma$, is the intersection of $\Sigma$ with an open set, and
  is dense in $\Sigma$.

Source: J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen
Prozessen*, Physikalische Zeitschrift 30 (1929), reprinted in *The Collected Works of Eugene Paul
Wigner*, Springer (1993), p. 294 (not read; unverified),
<https://doi.org/10.1007/978-3-662-02781-3_20>; V. I. Arnold, *Mathematical Methods of Classical
Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer (1989), Appendix 10
(not read; unverified), <https://doi.org/10.1007/978-1-4757-2063-1>. -/
public theorem_wanted complexDegenerateSet_codimension (n : ℕ) (hn : 2 ≤ n) :
    let herm : (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ) →
        Matrix (Fin n) (Fin n) ℂ := fun a => Matrix.of fun i j =>
      if h : i = j then (a.1 i : ℂ)
      else if h' : i < j then a.2 ⟨(i, j), h'⟩
      else star (a.2 ⟨(j, i), (lt_or_gt_of_ne h).resolve_left h'⟩)
    let realCoords : (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ) →
        (Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}) ⊕ {p : Fin n × Fin n // p.1 < p.2} → ℝ :=
      fun a => Sum.elim (Sum.elim a.1 fun p => (a.2 p).re) fun p => (a.2 p).im
    let D : Set ((Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ)) :=
      {a | HasRepeatedEigenvalue (herm a)}
    let pattern : (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ) → Multiset ℕ := fun a =>
      (herm a).charpoly.roots.toFinset.val.map fun μ => (herm a).charpoly.roots.count μ
    let stratum : Multiset ℕ → Set ((Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ)) :=
      fun κ => {a | pattern a = κ}
    let generic : Multiset ℕ := 2 ::ₘ Multiset.replicate (n - 2) 1
    (∃ P : MvPolynomial
        ((Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}) ⊕ {p : Fin n × Fin n // p.1 < p.2}) ℝ,
      D = {a | MvPolynomial.eval (realCoords a) P = 0}) ∧
    IsClosed D ∧
    {κ : Multiset ℕ | κ.sum = n ∧ 0 ∉ κ}.Finite ∧
    (D = ⋃ (κ : Multiset ℕ) (_ : κ.sum = n ∧ 0 ∉ κ ∧ ∃ k ∈ κ, 2 ≤ k), stratum κ) ∧
    (∀ κ : Multiset ℕ, κ.sum = n → 0 ∉ κ →
      IsEmbeddedSubmanifoldOfCodim ∞ (stratum κ) (κ.map fun k => k ^ 2 - 1).sum) ∧
    IsEmbeddedSubmanifoldOfCodim ∞ (stratum generic) 3 ∧
    stratum generic ⊆ D ∧
    (∃ O : Set ((Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ)), IsOpen O ∧
      stratum generic = O ∩ D) ∧
    D ⊆ closure (stratum generic)

/-- **Von Neumann–Wigner codimension count, the case $n=2$.** As stated by von Neumann and Wigner
(1929, reprint p. 294), the target statement to prove here: for reals $a,b,c$ and a complex number
$z$: the real symmetric matrix with rows $(a,b)$ and $(b,c)$ has a repeated eigenvalue if and only
if $a=c$ and $b=0$ (two real conditions), and the complex Hermitian matrix with rows $(a,z)$ and
$(\bar z,c)$ has a repeated eigenvalue if and only if $a=c$, $\operatorname{Re}z=0$ and
$\operatorname{Im}z=0$ (three real conditions).

Source: J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen
Prozessen*, Physikalische Zeitschrift 30 (1929), reprinted in *The Collected Works of Eugene Paul
Wigner*, Springer (1993), p. 294 (not read; unverified),
<https://doi.org/10.1007/978-3-662-02781-3_20>. -/
public theorem_wanted two_by_two_degenerate_iff (a b c : ℝ) (z : ℂ) :
    (HasRepeatedEigenvalue !![a, b; b, c] ↔ a = c ∧ b = 0) ∧
    (HasRepeatedEigenvalue !![(a : ℂ), z; star z, (c : ℂ)] ↔ a = c ∧ z.re = 0 ∧ z.im = 0)

end WantedExt.Chemistry.PotentialEnergySurfaces

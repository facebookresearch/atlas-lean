/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Nonvanishing of a noiseless Arora–Ge linearized constraint

The Arora–Ge polynomial with parameter $d$ is $P(T) = T\prod_{j=1}^{d}(T+j)(T-j)$. For a vector
$u$ of length $n$ and disjoint tuples of indeterminates $a = (a_1,\ldots,a_n)$ and
$z = (z_1,\ldots,z_n)$, expanding $P\bigl(\sum_j a_j(u_j - z_j)\bigr)$ in powers of $z$ with
coefficients that are polynomials in $a$ defines the coefficient polynomials $C_v(a)$, one for
each exponent vector $v$.

The main theorem works over $F = \mathbb Z/q\mathbb Z$ for a prime $q$, with integers $n \ge 1$
and $d \ge 0$ such that $D = 2d+1 < q$. If values $y_v \in F$ with $y_0 = 1$ are given for the
exponent vectors $v$ of total degree $|v| \le D$, and $y_{e_i} \ne u_i$ for some $i$, then the
linearized constraint $\sum_{|v| \le D} C_v(a)\,y_v$ is a nonzero polynomial in $a$.

The proof here looks at the part of the constraint that is linear in $a$: sending $a_i$ to a
dual-number unit $\varepsilon$ with $\varepsilon^2 = 0$ and every other $a_j$ to $0$ maps the
constraint to $\varepsilon\,c\,(u_i - y_{e_i})$, where $c = \prod_{j=1}^{d}(-j^2)$ is nonzero in
$F$ because $d < q$.

## References

* S. Arora and R. Ge, *New Algorithms for Learning in Presence of Errors*, ICALP 2011, Lecture
  Notes in Computer Science 6755, doi:10.1007/978-3-642-22006-7_34; ECCC TR10-066 revision 1,
  Section 3, Equation (9), proof of Theorem 3.3, Equation (11) and Lemma 3.4 (pp. 8–9), and
  Appendix D (p. 19) (not read; unverified).
-/

public section

open MvPolynomial

namespace Cslib.Crypto.PublicKey.Lattice

/-- **The Arora–Ge polynomial.** For a commutative ring $R$ and a natural number $d$, this is
$$P(T) = T\prod_{j=1}^{d}(T+j)(T-j) \in R[T],$$
with each integer $j$ read in $R$. For $d = 0$ the product is empty, so $P(T) = T$.

Source: S. Arora and R. Ge, *New Algorithms for Learning in Presence of Errors*, ICALP 2011
(ECCC TR10-066 revision 1, Section 3, Equation (9)) (not read; unverified). -/
noncomputable def aroraGePolynomial (R : Type*) [CommRing R] (d : ℕ) : Polynomial R :=
  Polynomial.X * ∏ j ∈ Finset.Icc 1 d,
    (Polynomial.X + Polynomial.C (j : R)) * (Polynomial.X - Polynomial.C (j : R))

/-- **Coefficient polynomials of an Arora–Ge constraint.** Let $R$ be a commutative ring, $n$
and $d$ natural numbers, $u = (u_1,\ldots,u_n) \in R^n$, and let $a = (a_1,\ldots,a_n)$ and
$z = (z_1,\ldots,z_n)$ be disjoint tuples of indeterminates. Expand
$$P\Bigl(\sum_{j=1}^{n} a_j(u_j - z_j)\Bigr) = \sum_v C_v(a)\,z^v$$
in the polynomial ring in $z$ whose coefficients are polynomials in $a$ over $R$, where $P$ is
the Arora–Ge polynomial $T\prod_{j=1}^{d}(T+j)(T-j)$ and $z^v = \prod_j z_j^{v_j}$ for an
exponent vector $v$ of natural numbers. For each such $v$ this is the coefficient
$C_v(a) \in R[a_1,\ldots,a_n]$ of $z^v$.

Source: S. Arora and R. Ge, *New Algorithms for Learning in Presence of Errors*, ICALP 2011
(ECCC TR10-066 revision 1, Section 3, Equation (9) and proof of Theorem 3.3)
(not read; unverified). -/
noncomputable def aroraGeCoeff {R : Type*} [CommRing R] {n : ℕ} (d : ℕ) (u : Fin n → R)
    (v : Fin n →₀ ℕ) : MvPolynomial (Fin n) R :=
  (Polynomial.aeval (∑ j, C (X j) * (C (C (u j)) - X j) :
      MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) (aroraGePolynomial R d)).coeff v

/-- **A noiseless Arora–Ge linearized constraint is nonzero.** Let $q$ be a prime,
$F = \mathbb Z/q\mathbb Z$, and let $n \ge 1$ and $d \ge 0$ be integers with $D = 2d+1 < q$.
Fix $u \in F^n$, and let $C_v(a) \in F[a_1,\ldots,a_n]$ be the coefficient of $z^v$ in
$P\bigl(\sum_{j=1}^{n} a_j(u_j - z_j)\bigr)$, expanded in powers of $z$ with coefficients that
are polynomials in $a$, where $P(T) = T\prod_{j=1}^{d}(T+j)(T-j)$ is the Arora–Ge polynomial and
$a$, $z$ are disjoint tuples of indeterminates. Let $y_v \in F$ be given for each exponent
vector $v$; only those with total degree $|v| = \sum_j v_j \le D$ enter. Assume $y_0 = 1$ for
the zero vector. If $y_{e_i} \ne u_i$ for at least one $i$, where $e_i$ has a $1$ in position
$i$ and zeros elsewhere, then
$$\sum_{|v| \le D} C_v(a)\,y_v \ne 0$$
as a polynomial in $F[a_1,\ldots,a_n]$.

The hypothesis $n \ge 1$ is part of the statement but not needed by the proof: for $n = 0$ there
is no index $i$, so the assumption on $y$ cannot hold.

Source: S. Arora and R. Ge, *New Algorithms for Learning in Presence of Errors*, ICALP 2011
(ECCC TR10-066 revision 1, Section 3, Equation (9), proof of Theorem 3.3, Equation (11) and
Lemma 3.4, pp. 8–9, and Appendix D, p. 19) (not read; unverified). -/
theorem aroraGe_linearizedConstraint_ne_zero {q : ℕ} [Fact q.Prime] {n d : ℕ} (_hn : 1 ≤ n)
    (hdq : 2 * d + 1 < q) (u : Fin n → ZMod q) (y : (Fin n →₀ ℕ) → ZMod q) (hy0 : y 0 = 1)
    (hy : ∃ i, y (Finsupp.single i 1) ≠ u i) :
    ∑ v ∈ (Finsupp.finite_of_degree_le (σ := Fin n) (2 * d + 1)).toFinset,
      aroraGeCoeff d u v * C (y v) ≠ 0 := by
  obtain ⟨i, hi⟩ := hy
  set S := (Finsupp.finite_of_degree_le (σ := Fin n) (2 * d + 1)).toFinset
  -- Send `a i` to the dual-number unit `ε` and every other `a j` to `0`.
  let θ : MvPolynomial (Fin n) (ZMod q) →ₐ[ZMod q] DualNumber (ZMod q) :=
    aeval fun j => if j = i then DualNumber.eps else 0
  set L : MvPolynomial (Fin n) (MvPolynomial (Fin n) (ZMod q)) :=
    ∑ j, C (X j) * (C (C (u j)) - X j) with hL
  set θL : MvPolynomial (Fin n) (DualNumber (ZMod q)) := map (θ : _ →+* _) L with hθL
  have hθL' : θL = C DualNumber.eps * (C (algebraMap (ZMod q) _ (u i)) - X i) := by
    simp [hθL, hL, θ, map_sum, Finset.sum_ite_eq', apply_ite]
  have hsq : θL * θL = 0 := by
    rw [hθL']
    calc _ = C (DualNumber.eps * DualNumber.eps) * ((C (algebraMap (ZMod q) _ (u i)) - X i) *
          (C (algebraMap (ZMod q) _ (u i)) - X i)) := by rw [C_mul]; ring
      _ = 0 := by simp
  -- Since the image of the linear form squares to zero, each factor `(L + j) (L - j)` becomes
  -- the constant `-j ^ 2`.
  set k : ZMod q := ∏ j ∈ Finset.Icc 1 d, (-((j : ZMod q) * (j : ZMod q))) with hk
  have hmapP : map (θ : _ →+* _) (Polynomial.aeval L (aroraGePolynomial (ZMod q) d)) =
      θL * C (algebraMap (ZMod q) _ k) := by
    simp only [aroraGePolynomial, map_mul, map_prod, Polynomial.aeval_X, map_add, map_sub,
      Polynomial.aeval_C]
    rw [← hθL, hk, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    have hc : map (θ : MvPolynomial (Fin n) (ZMod q) →+* DualNumber (ZMod q))
        (algebraMap (ZMod q) (MvPolynomial (Fin n) (MvPolynomial (Fin n) (ZMod q))) (x : ZMod q)) =
        C (algebraMap (ZMod q) _ (x : ZMod q)) := by
      simp
    rw [hc]
    simp only [map_neg, map_mul]
    linear_combination hsq
  have hterm : ∀ v, θ (aroraGeCoeff d u v * C (y v)) = DualNumber.eps * algebraMap (ZMod q) _
      (k * y v * ((if 0 = v then u i else 0) - (if Finsupp.single i 1 = v then 1 else 0))) := by
    intro v
    have hcv : θ (aroraGeCoeff d u v) =
        (map (θ : MvPolynomial (Fin n) (ZMod q) →+* DualNumber (ZMod q))
          (Polynomial.aeval L (aroraGePolynomial (ZMod q) d))).coeff v := (coeff_map _ _ _).symm
    rw [map_mul, hcv, hmapP, mul_comm θL, coeff_C_mul, hθL', coeff_C_mul, coeff_sub, coeff_C,
      coeff_X]
    simp only [θ, aeval_C, map_mul, map_sub, apply_ite (algebraMap (ZMod q) (DualNumber (ZMod q))),
      map_zero, map_one]
    ring
  have h0S : (0 : Fin n →₀ ℕ) ∈ S := by simp [S]
  have heS : Finsupp.single i 1 ∈ S := by simp [S]
  intro hG
  have h1 := congrArg θ hG
  rw [map_sum, map_zero, Finset.sum_congr rfl fun v _ => hterm v, ← Finset.mul_sum, ← map_sum]
    at h1
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, h0S, heS,
    ite_true, hy0] at h1
  -- The `ε`-component of the image is `k * (u i - y (e i))`.
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp only [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, one_mul,
    zero_add, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_zero] at h2
  have hk0 : k ≠ 0 := by
    rw [hk, Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjq : (j : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    exact neg_ne_zero.mpr (mul_ne_zero hjq hjq)
  have : u i - y (Finsupp.single i 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  exact mul_ne_zero hk0 this (by linear_combination h2)

end Cslib.Crypto.PublicKey.Lattice

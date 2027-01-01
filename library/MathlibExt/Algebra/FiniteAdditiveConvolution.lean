/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolution
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite additive convolution and the inverse-Φ inequality in degrees 2 and 3

This module defines the finite additive convolution of polynomials, the functional $\Phi$ of a
real polynomial and the inverse-$\Phi$ inequality, and proves the inequality in degrees 2 and 3.

* For a natural number $n$ and polynomials $p, q$ over a field, let $a_i$ be the coefficient of
  $X^{n-i}$ in $p$ and $b_j$ that of $X^{n-j}$ in $q$. Then `finiteAdditiveConvolution n p q` is
  $p \boxplus_n q = \sum_{k=0}^{n} c_k X^{n-k}$, where
  $c_k = \sum_{i+j=k} \frac{(n-i)!\,(n-j)!}{n!\,(n-k)!}\, a_i b_j$. The inputs need not be
  monic, and their coefficients of $X^m$ for $m > n$ are not used. Over a field of
  characteristic zero, the setting of the source, no factorial in the formula vanishes; in
  positive characteristic a vanishing denominator gives zero, as in
  `Polynomial.finiteFreeAdditiveConvolution`.
* For a real polynomial $p$, `Phi p` is $\infty$ when $p$ has a repeated real root, and otherwise
  $\sum_{\lambda} \bigl(\sum_{\mu \ne \lambda} 1 / (\lambda - \mu)\bigr)^2$, where $\lambda$
  and $\mu$ range over the real roots of $p$, read as an extended nonnegative real. Roots that
  are not real play no part, and the zero polynomial counts as having no roots, so
  $\Phi(0) = 0$.
* `FourProp p q n` is the statement that if the real polynomials $p$ and $q$ are monic of degree
  $n$ and each has $n$ real roots counted with multiplicity, then
  $1 / \Phi(p) + 1 / \Phi(q) \le 1 / \Phi(p \boxplus_n q)$, read in the extended nonnegative
  reals, where $1/0 = \infty$ and $1/\infty = 0$. `fourPropTwo` and `fourPropThree` are this
  statement for all real $p$ and $q$ in degrees 2 and 3.

The documented declarations keep the names they had as wanted statements.

## Main definitions

* `finiteAdditiveConvolution n p q`: the finite additive convolution $p \boxplus_n q$.
* `Phi p`: the functional $\Phi(p)$ of a real polynomial, in the extended nonnegative reals.
* `FourProp p q n`: the inequality for given $p$, $q$ and $n$, under its hypotheses.
* `fourPropTwo` and `fourPropThree`: the inequality for all real $p$ and $q$ in degrees 2 and 3.

## Main results

* `fourPropTwo_holds`: the inequality holds in degree 2.
* `fourPropThree_holds`: the inequality holds in degree 3.

## Implementation notes

`finiteAdditiveConvolution` is the same formula as `Polynomial.finiteFreeAdditiveConvolution`
(`finiteAdditiveConvolution_eq_finiteFreeAdditiveConvolution`). For monic quadratics with real
roots $a, b$ and $c, d$, the convolution is monic with real roots whose squared gap is
$(a - b)^2 + (c - d)^2$ (`finiteAdditiveConvolution_two` gives its coefficients), while
$1 / \Phi$ of a monic quadratic with real roots $a, b$ is $(a - b)^2 / 2$
(`one_div_Phi_eq_of_roots_eq`). So for such quadratics the inequality is an equality
(`one_div_Phi_finiteAdditiveConvolution_two`). Monicity is not needed there: $\Phi$ depends only
on the roots and $\boxplus_2$ is bilinear, so the leading coefficients drop out.

In degree 3, a monic cubic $x^3 + B x^2 + C x + D$ is $y^3 + P y + Q$ in $y = x + B / 3$, with
$P = C - B^2 / 3$ and $Q = D - B C / 3 + 2 B^3 / 27$; for monic cubics, $P$ and $Q$ add under
$\boxplus_3$ (`finiteAdditiveConvolution_three` gives its coefficients). For a monic cubic with
real roots $a, b, c$, $1 / \Phi$ is
$2 ((a - b)(a - c)(b - c))^2 / ((a - b)^2 + (a - c)^2 + (b - c)^2)^2$
(`one_div_Phi_eq_of_roots_eq_three`), which is $(-4 P^3 - 27 Q^2) / (18 P^2)$ when $P \ne 0$, and
$0$ when $P = 0$, a triple root. For $P < 0$ this is $-2 P / 9 - 3 Q^2 / (2 P^2)$, so the
inequality comes down to $(Q_1 + Q_2)^2 / (P_1 + P_2)^2 \le Q_1^2 / P_1^2 + Q_2^2 / P_2^2$ for
$P_1, P_2 < 0$. A real cubic has three real roots or at most one, counted with multiplicity, and
in the second case its $\Phi$ is $0$, so the proof does not need the real-rootedness of
$p \boxplus_3 q$.

## References

* M. Abouzaid, A. J. Blumberg, M. Hairer, J. Kileel, T. G. Kolda, P. D. Nelson, D. Spielman,
  N. Srivastava, R. Ward, S. Weinberger and L. Williams, *First Proof*,
  [arXiv:2602.05192v2](https://arxiv.org/abs/2602.05192v2) (2026, unrefereed). Section 2,
  Question 4 (p. 5), defines $p \boxplus_n q$ by the formula above for monic $p$ and $q$ of
  degree $n$, and $\Phi_n(p)$ for a monic polynomial $p(x) = \prod_{i \le n} (x - \lambda_i)$
  as $\sum_{i \le n} \bigl(\sum_{j \ne i} 1 / (\lambda_i - \lambda_j)\bigr)^2$, and as $\infty$
  when $p$ has a multiple root; it asks whether
  $1 / \Phi_n(p \boxplus_n q) \ge 1 / \Phi_n(p) + 1 / \Phi_n(q)$ for all monic real-rooted $p$
  and $q$ of degree $n$. Appendix B.4, J. Garza Vargas, N. Srivastava and Z. Stier, *The finite
  free Stam inequality*, calls $\Phi_n(p)$ the finite free Fisher information of a real-rooted
  $p$ and states the inequality for every degree $n$ as Theorem B.1. The proofs
  here, for $n = 2$ and $n = 3$, are direct.
-/

namespace MathlibExt.Algebra.FiniteAdditiveConvolutionWanted

open Polynomial

variable {F : Type} [Field F]

@[expose] public section

/-- The finite additive convolution of `p` and `q`, over any field. Over a field of characteristic
zero, the setting of the source, no factorial in the formula vanishes; that setting is a special
case. -/
noncomputable def finiteAdditiveConvolution
    (n : ℕ) (p q : Polynomial F) : Polynomial F :=
  let c := fun k => ∑ ij ∈ Finset.antidiagonal (k : ℕ),
      ((Nat.factorial (n - ij.1)) * (Nat.factorial (n - ij.2)) : F) /
        ((Nat.factorial n) * (Nat.factorial (n - k)) : F) * p.coeff (n - ij.1) *
        q.coeff (n - ij.2)
  ∑ k ∈ Finset.range (n + 1), c k • X ^ (n - k)

local notation p " (⊞_" n ")" q:65 => finiteAdditiveConvolution n p q

/-- The `Φ` potential of a polynomial. -/
noncomputable def Phi (p : Polynomial ℝ) : ENNReal :=
  if p.roots.Nodup then
    let roots := p.roots.toFinset
    (∑ i ∈ roots, (∑ j ∈ roots.erase i, 1 / (i - j)) ^ 2).toNNReal
  else
    ⊤

/-- The inverse-`Φ` superadditivity for convolutions. -/
def FourProp (p q : Polynomial ℝ) (n : ℕ) : Prop :=
  p.degree = n → p.roots.card = n → q.degree = n → q.roots.card = n →
    p.Monic → q.Monic → 1 / Phi p + 1 / Phi q ≤ 1 / Phi (p (⊞_n) q)

/-- The inequality holds in degree 2. -/
def fourPropTwo : Prop :=
  ∀ (p q : Polynomial ℝ), FourProp p q 2

/--
The statement that for all real polynomials $p$ and $q$ that are monic of degree 3 and each have 3
real roots counted with multiplicity, $1 / \Phi(p) + 1 / \Phi(q) \le 1 / \Phi(p \boxplus_3 q)$,
read in the extended nonnegative reals, where $1/0 = \infty$ and $1/\infty = 0$. Here $\Phi(p)$
(`Phi`) is $\infty$ when $p$ has a repeated real root and otherwise
$\sum_{\lambda} \bigl(\sum_{\mu \ne \lambda} 1 / (\lambda - \mu)\bigr)^2$, where $\lambda$ and
$\mu$ range over the real roots of $p$, and $p \boxplus_3 q$ is the finite additive convolution
`finiteAdditiveConvolution 3 p q`.

Source: M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026, unrefereed), Section 2,
Question 4 (p. 5), which asks whether this inequality holds for monic real-rooted $p$ and $q$ of
every degree $n$; this is its case $n = 3$.
-/
def fourPropThree : Prop :=
  ∀ (p q : Polynomial ℝ), FourProp p q 3

end

-- `finiteAdditiveConvolution` is the formula of `Polynomial.finiteFreeAdditiveConvolution`.
public theorem finiteAdditiveConvolution_eq_finiteFreeAdditiveConvolution (n : ℕ)
    (p q : F[X]) :
    finiteAdditiveConvolution n p q = Polynomial.finiteFreeAdditiveConvolution n p q := by
  simp only [finiteAdditiveConvolution, Polynomial.finiteFreeAdditiveConvolution, smul_eq_C_mul]

-- The convolution in degree 2, coefficient by coefficient.
public theorem finiteAdditiveConvolution_two [NeZero (2 : F)] (p q : F[X]) :
    finiteAdditiveConvolution 2 p q =
      C (p.coeff 2 * q.coeff 2) * X ^ 2 + C (p.coeff 2 * q.coeff 1 + p.coeff 1 * q.coeff 2) * X +
        C (p.coeff 2 * q.coeff 0 + p.coeff 1 * q.coeff 1 / 2 + p.coeff 0 * q.coeff 2) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  simp only [finiteAdditiveConvolution, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_C_mul, zero_add]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero, Nat.sub_self, zero_add, pow_zero, pow_one]
  simp only [mul_one, one_mul]
  congr 1
  · congr 1
    · congr 2; field_simp
    · congr 2; field_simp
  · congr 1; field_simp

private theorem coeff_X_sub_C_mul_X_sub_C (a b : ℝ) :
    ((X - C a) * (X - C b)).coeff 2 = 1 ∧ ((X - C a) * (X - C b)).coeff 1 = -(a + b) ∧
      ((X - C a) * (X - C b)).coeff 0 = a * b := by
  have h : (X - C a) * (X - C b) = X ^ 2 + C (-(a + b)) * X + C (a * b) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [h]
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X, coeff_C, coeff_X_pow]

-- A monic real quadratic with two real roots is the product of its two linear factors.
private theorem exists_eq_X_sub_C_mul_X_sub_C {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = 2)
    (hr : p.roots.card = 2) :
    ∃ a b : ℝ, p.roots = {a, b} ∧ p = (X - C a) * (X - C b) := by
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hr
  refine ⟨a, b, hab, ?_⟩
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (by rw [hr, hd]), hab]
  simp

private theorem roots_X_sub_C_mul_X_sub_C (a b : ℝ) :
    ((X - C a) * (X - C b)).roots = {a, b} := by
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)), roots_X_sub_C,
    roots_X_sub_C]
  rfl

-- `1 / Φ` of a real polynomial whose real roots, with multiplicity, are `a` and `b`.
public theorem one_div_Phi_eq_of_roots_eq {p : ℝ[X]} {a b : ℝ} (h : p.roots = {a, b}) :
    1 / Phi p = ENNReal.ofReal ((a - b) ^ 2 / 2) := by
  unfold Phi
  rw [h]
  by_cases hab : a = b
  · subst hab
    have hnd : ¬ ({a, a} : Multiset ℝ).Nodup := by simp
    simp only [hnd, ↓reduceIte]
    simp
  · have hnd : ({a, b} : Multiset ℝ).Nodup := by simp [hab]
    have hfin : ({a, b} : Multiset ℝ).toFinset = {a, b} := by simp
    have hpos : 0 < 2 / (a - b) ^ 2 :=
      div_pos two_pos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.mpr hab)).symm)
    simp only [hnd, ↓reduceIte]
    rw [hfin, Finset.sum_pair hab, Finset.erase_insert (by simpa using hab),
      Finset.erase_insert_of_ne hab, Finset.erase_singleton, insert_empty_eq,
      Finset.sum_singleton, Finset.sum_singleton, show b - a = -(a - b) by ring, div_neg, neg_sq,
      ← two_mul, div_pow, one_pow, mul_one_div]
    change 1 / ENNReal.ofReal (2 / (a - b) ^ 2) = _
    rw [one_div, ← ENNReal.ofReal_inv_of_pos hpos, inv_div]

-- For real quadratics with two real roots each, the inverse-Φ inequality is an equality.
public theorem one_div_Phi_finiteAdditiveConvolution_two {p q : ℝ[X]}
    (hpd : p.natDegree = 2) (hpr : p.roots.card = 2) (hqd : q.natDegree = 2)
    (hqr : q.roots.card = 2) :
    1 / Phi (finiteAdditiveConvolution 2 p q) = 1 / Phi p + 1 / Phi q := by
  -- The monic case.
  have monic {p q : ℝ[X]} (hp : p.Monic) (hpd : p.natDegree = 2) (hpr : p.roots.card = 2)
      (hq : q.Monic) (hqd : q.natDegree = 2) (hqr : q.roots.card = 2) :
      1 / Phi (finiteAdditiveConvolution 2 p q) = 1 / Phi p + 1 / Phi q := by
    obtain ⟨a, b, hpab, rfl⟩ := exists_eq_X_sub_C_mul_X_sub_C hp hpd hpr
    obtain ⟨c, d, hqcd, rfl⟩ := exists_eq_X_sub_C_mul_X_sub_C hq hqd hqr
    obtain ⟨hp2, hp1, hp0⟩ := coeff_X_sub_C_mul_X_sub_C a b
    obtain ⟨hq2, hq1, hq0⟩ := coeff_X_sub_C_mul_X_sub_C c d
    -- The roots of the convolution are `(S ± √D) / 2`.
    set D := (a - b) ^ 2 + (c - d) ^ 2 with hD
    have hD0 : 0 ≤ D := by positivity
    set S := a + b + (c + d) with hS
    set μ := (S + √D) / 2 with hμ
    set ν := (S - √D) / 2 with hν
    have hconv : finiteAdditiveConvolution 2 ((X - C a) * (X - C b)) ((X - C c) * (X - C d)) =
        (X - C μ) * (X - C ν) := by
      have hsum : μ + ν = S := by rw [hμ, hν]; ring
      have hprod : μ * ν = a * b + c * d + (a + b) * (c + d) / 2 := by
        rw [hμ, hν]
        nlinarith [Real.sq_sqrt hD0]
      have e : (X - C μ) * (X - C ν) = X ^ 2 - C (μ + ν) * X + C (μ * ν) := by
        simp only [map_add, map_mul]
        ring
      rw [finiteAdditiveConvolution_two, hp2, hp1, hp0, hq2, hq1, hq0, e, hsum, hprod, hS]
      simp only [div_eq_mul_inv, map_add, map_mul, map_neg, map_one]
      ring
    rw [hconv, one_div_Phi_eq_of_roots_eq (roots_X_sub_C_mul_X_sub_C μ ν),
      one_div_Phi_eq_of_roots_eq hpab, one_div_Phi_eq_of_roots_eq hqcd,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [show μ - ν = √D by rw [hμ, hν]; ring, Real.sq_sqrt hD0, hD]
    ring
  -- `Φ` sees only the roots, and the convolution is bilinear, so leading coefficients drop out.
  have normal {p : ℝ[X]} (hpd : p.natDegree = 2) (hpr : p.roots.card = 2) :
      ∃ (l : ℝ) (p' : ℝ[X]), l ≠ 0 ∧ p'.Monic ∧ p'.natDegree = 2 ∧ p'.roots.card = 2 ∧
        p = C l * p' := by
    have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hpd)
    have hl' : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hl
    refine ⟨p.leadingCoeff, C p.leadingCoeff⁻¹ * p, hl,
      monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hl), ?_, ?_, ?_⟩
    · rw [natDegree_C_mul hl', hpd]
    · rw [roots_C_mul _ hl', hpr]
    · rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
  have phi_scale (l : ℝ) (hl : l ≠ 0) (r : ℝ[X]) : Phi (C l * r) = Phi r := by
    unfold Phi; rw [roots_C_mul _ hl]
  have conv_scale (l m : ℝ) (r s : ℝ[X]) : finiteAdditiveConvolution 2 (C l * r) (C m * s) =
      C (l * m) * finiteAdditiveConvolution 2 r s := by
    rw [finiteAdditiveConvolution_two, finiteAdditiveConvolution_two]
    simp only [coeff_C_mul, mul_add, ← mul_assoc, ← C_mul]
    congr 3 <;> ring_nf
  obtain ⟨l, p', hl, hp', hpd', hpr', rfl⟩ := normal hpd hpr
  obtain ⟨m, q', hm, hq', hqd', hqr', rfl⟩ := normal hqd hqr
  rw [conv_scale, phi_scale _ (mul_ne_zero hl hm), phi_scale _ hl, phi_scale _ hm]
  exact monic hp' hpd' hpr' hq' hqd' hqr'

/--
For real polynomials $p$ and $q$ that are monic of degree 2 and each have 2 real roots counted with
multiplicity, $1 / \Phi(p) + 1 / \Phi(q) \le 1 / \Phi(p \boxplus_2 q)$, read in the extended
nonnegative reals.

Source: J. Garza Vargas, N. Srivastava and Z. Stier, *The finite free Stam inequality*, Appendix B.4
of M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026, unrefereed), Theorem B.1,
https://arxiv.org/abs/2602.05192v2, which states the inequality for monic real-rooted $p$ and $q$ of
every degree $n$; this is its case $n = 2$.
-/
public theorem fourPropTwo_holds : fourPropTwo := by
  intro p q hpd hpr hqd hqr hp hq
  exact (one_div_Phi_finiteAdditiveConvolution_two (natDegree_eq_of_degree_eq_some hpd) hpr
    (natDegree_eq_of_degree_eq_some hqd) hqr).ge

-- The convolution in degree 3, coefficient by coefficient.
public theorem finiteAdditiveConvolution_three [NeZero (2 : F)] [NeZero (3 : F)] (p q : F[X]) :
    finiteAdditiveConvolution 3 p q =
      C (p.coeff 3 * q.coeff 3) * X ^ 3 +
        C (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3) * X ^ 2 +
        C (p.coeff 3 * q.coeff 1 + 2 / 3 * (p.coeff 2 * q.coeff 2) + p.coeff 1 * q.coeff 3) * X +
        C (p.coeff 3 * q.coeff 0 + 1 / 3 * (p.coeff 2 * q.coeff 1 + p.coeff 1 * q.coeff 2) +
          p.coeff 0 * q.coeff 3) := by
  simp only [finiteAdditiveConvolution, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_C_mul, zero_add]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero, Nat.sub_self, zero_add, pow_zero, pow_one]
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have h3 : (3 : F) ≠ 0 := NeZero.ne 3
  simp only [mul_one, one_mul]
  congr 1
  · congr 1
    · congr 1
      · congr 2; field_simp
      · congr 2; field_simp
    · congr 2; field_simp
  · congr 1; field_simp; ring

private theorem coeff_cubic (a b c d : F) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff 3 = a ∧
      (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff 2 = b ∧
      (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff 1 = c ∧
      (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff 0 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_X, coeff_C, coeff_X_pow]

-- A monic real cubic with three real roots is the product of its three linear factors.
private theorem exists_eq_X_sub_C_mul_X_sub_C_mul_X_sub_C {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = 3) (hr : p.roots.card = 3) :
    ∃ a b c : ℝ, p.roots = {a, b, c} ∧ p = (X - C a) * (X - C b) * (X - C c) := by
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hr
  refine ⟨a, b, c, habc, ?_⟩
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (by rw [hr, hd]), habc]
  simp [mul_assoc]

private theorem X_sub_C_mul_X_sub_C_mul_X_sub_C (a b c : ℝ) :
    (X - C a) * (X - C b) * (X - C c) =
      C 1 * X ^ 3 + C (-(a + b + c)) * X ^ 2 + C (a * b + a * c + b * c) * X +
        C (-(a * b * c)) := by
  simp only [map_neg, map_add, map_mul, map_one]
  ring

-- The centred coefficients of a cubic: `x³ + B x² + C x + D` is `y³ + P y + Q` in `y = x + B / 3`.
private noncomputable def cubicP (p : ℝ[X]) : ℝ := p.coeff 1 - p.coeff 2 ^ 2 / 3

private noncomputable def cubicQ (p : ℝ[X]) : ℝ :=
  p.coeff 0 - p.coeff 2 * p.coeff 1 / 3 + 2 * p.coeff 2 ^ 3 / 27

-- The sum and the product of the squared root gaps of a cubic with roots `a, b, c`.
private theorem gaps_eq {p : ℝ[X]} {a b c : ℝ} (h : p = (X - C a) * (X - C b) * (X - C c)) :
    (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 = -6 * cubicP p ∧
      ((a - b) * (a - c) * (b - c)) ^ 2 = -4 * cubicP p ^ 3 - 27 * cubicQ p ^ 2 := by
  obtain ⟨-, h2, h1, h0⟩ :=
    coeff_cubic (1 : ℝ) (-(a + b + c)) (a * b + a * c + b * c) (-(a * b * c))
  rw [← X_sub_C_mul_X_sub_C_mul_X_sub_C, ← h] at h2 h1 h0
  unfold cubicP cubicQ
  rw [h2, h1, h0]
  constructor <;> ring

-- The centred coefficients add under the convolution of monic cubics.
private theorem cubicP_cubicQ_finiteAdditiveConvolution_three {p q : ℝ[X]} (hp : p.coeff 3 = 1)
    (hq : q.coeff 3 = 1) :
    cubicP (finiteAdditiveConvolution 3 p q) = cubicP p + cubicP q ∧
      cubicQ (finiteAdditiveConvolution 3 p q) = cubicQ p + cubicQ q := by
  obtain ⟨-, h2, h1, h0⟩ := coeff_cubic (p.coeff 3 * q.coeff 3)
    (p.coeff 3 * q.coeff 2 + p.coeff 2 * q.coeff 3)
    (p.coeff 3 * q.coeff 1 + 2 / 3 * (p.coeff 2 * q.coeff 2) + p.coeff 1 * q.coeff 3)
    (p.coeff 3 * q.coeff 0 + 1 / 3 * (p.coeff 2 * q.coeff 1 + p.coeff 1 * q.coeff 2) +
      p.coeff 0 * q.coeff 3)
  rw [← finiteAdditiveConvolution_three] at h2 h1 h0
  unfold cubicP cubicQ
  rw [h2, h1, h0, hp, hq]
  constructor <;> ring

private theorem Phi_eq_zero_of_card_roots_le_one {p : ℝ[X]} (h : p.roots.card ≤ 1) :
    Phi p = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [Multiset.card_eq_zero] at h0
    simp [Phi, h0]
  · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp h1
    simp [Phi, hx]

-- A real cubic never has exactly two real roots, counted with multiplicity.
private theorem card_roots_ne_two {p : ℝ[X]} (hd : p.natDegree = 3) : p.roots.card ≠ 2 := by
  intro h2
  have hp0 : p ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨g, hg⟩ := prod_multiset_X_sub_C_dvd p
  have hsm : (p.roots.map fun a => X - C a).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hp0 hg
  have hgd : g.natDegree = 1 := by
    have := congrArg natDegree hg
    rw [natDegree_mul hsm.ne_zero hg0, natDegree_multiset_prod_X_sub_C_eq_card, h2, hd] at this
    omega
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq hg0).mpr hgd)
  have hroots : p.roots = p.roots + g.roots := by
    conv_lhs => rw [hg]
    rw [roots_mul (hg ▸ hp0), roots_multiset_prod_X_sub_C]
  have hx' : x ∈ g.roots := (mem_roots hg0).mpr hx
  have := congrArg Multiset.card hroots
  rw [Multiset.card_add] at this
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨x, hx'⟩
  omega

-- `1 / Φ` of a real polynomial whose real roots, with multiplicity, are `a`, `b` and `c`.
public theorem one_div_Phi_eq_of_roots_eq_three {p : ℝ[X]} {a b c : ℝ} (h : p.roots = {a, b, c}) :
    1 / Phi p = ENNReal.ofReal (2 * ((a - b) * (a - c) * (b - c)) ^ 2 /
      ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) ^ 2) := by
  unfold Phi
  rw [h]
  by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨hab, hac, hbc⟩ := hd
    have hnd : ({a, b, c} : Multiset ℝ).Nodup := by simp [hab, hac, hbc]
    simp only [hnd, ↓reduceIte]
    have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h2 : a - c ≠ 0 := sub_ne_zero.mpr hac
    have h3 : b - c ≠ 0 := sub_ne_zero.mpr hbc
    have hfin : ({a, b, c} : Multiset ℝ).toFinset = {a, b, c} := by simp
    have ea : ({a, b, c} : Finset ℝ).erase a = {b, c} := Finset.erase_insert (by simp [hab, hac])
    have eb : ({a, b, c} : Finset ℝ).erase b = {a, c} := by
      rw [Finset.erase_insert_of_ne hab, Finset.erase_insert (by simp [hbc])]
    have ec : ({a, b, c} : Finset ℝ).erase c = {a, b} := by
      rw [Finset.erase_insert_of_ne hac, Finset.erase_insert_of_ne hbc, Finset.erase_singleton,
        insert_empty_eq]
    have hsum : (∑ i ∈ ({a, b, c} : Finset ℝ),
        (∑ j ∈ ({a, b, c} : Finset ℝ).erase i, 1 / (i - j)) ^ 2) =
        ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) ^ 2 /
          (2 * ((a - b) * (a - c) * (b - c)) ^ 2) := by
      rw [Finset.sum_insert (show a ∉ ({b, c} : Finset ℝ) by simp [hab, hac]),
        Finset.sum_insert (show b ∉ ({c} : Finset ℝ) by simp [hbc]), Finset.sum_singleton, ea,
        eb, ec, Finset.sum_pair hbc, Finset.sum_pair hac, Finset.sum_pair hab]
      have h4 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have h5 : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
      have h6 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
      field_simp
      ring
    have hPi : 0 < ((a - b) * (a - c) * (b - c)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h1 h2) h3)).symm
    have hSig : 0 < (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 := by
      have := lt_of_le_of_ne (sq_nonneg (a - b)) (pow_ne_zero 2 h1).symm
      linarith [sq_nonneg (a - c), sq_nonneg (b - c)]
    have hpos : 0 < ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) ^ 2 /
        (2 * ((a - b) * (a - c) * (b - c)) ^ 2) := div_pos (pow_pos hSig 2) (mul_pos two_pos hPi)
    rw [hfin, hsum]
    change 1 / ENNReal.ofReal (((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) ^ 2 /
        (2 * ((a - b) * (a - c) * (b - c)) ^ 2)) = _
    rw [one_div, ← ENNReal.ofReal_inv_of_pos hpos, inv_div]
  · have hz : (a - b) * (a - c) * (b - c) = 0 := by
      by_contra hne
      apply hd
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> apply hne <;> simp [heq]
    have hnd : ¬ ({a, b, c} : Multiset ℝ).Nodup := by
      intro hn
      apply hd
      simp at hn
      tauto
    simp only [hnd, ↓reduceIte, hz]
    simp

-- The real inequality behind the degree-3 case, in the centred coefficients.
private theorem key_ineq {P₁ Q₁ P₂ Q₂ : ℝ}
    (hD₁ : 0 ≤ -4 * P₁ ^ 3 - 27 * Q₁ ^ 2) (hD₂ : 0 ≤ -4 * P₂ ^ 3 - 27 * Q₂ ^ 2) :
    2 * (-4 * P₁ ^ 3 - 27 * Q₁ ^ 2) / (-6 * P₁) ^ 2 +
        2 * (-4 * P₂ ^ 3 - 27 * Q₂ ^ 2) / (-6 * P₂) ^ 2 ≤
      2 * (-4 * (P₁ + P₂) ^ 3 - 27 * (Q₁ + Q₂) ^ 2) / (-6 * (P₁ + P₂)) ^ 2 := by
  have hP₁ : P₁ ≤ 0 := by
    by_contra! h; nlinarith [pow_pos h 3, sq_nonneg Q₁]
  have hP₂ : P₂ ≤ 0 := by
    by_contra! h; nlinarith [pow_pos h 3, sq_nonneg Q₂]
  rcases hP₁.lt_or_eq with h₁ | rfl
  · rcases hP₂.lt_or_eq with h₂ | rfl
    · have h₁₂ : P₁ + P₂ < 0 := by linarith
      have e₁ : 2 * (-4 * P₁ ^ 3 - 27 * Q₁ ^ 2) / (-6 * P₁) ^ 2 =
          -2 * P₁ / 9 - 3 / 2 * (Q₁ ^ 2 / P₁ ^ 2) := by
        field_simp
        ring
      have e₂ : 2 * (-4 * P₂ ^ 3 - 27 * Q₂ ^ 2) / (-6 * P₂) ^ 2 =
          -2 * P₂ / 9 - 3 / 2 * (Q₂ ^ 2 / P₂ ^ 2) := by
        field_simp
        ring
      have e₃ : 2 * (-4 * (P₁ + P₂) ^ 3 - 27 * (Q₁ + Q₂) ^ 2) / (-6 * (P₁ + P₂)) ^ 2 =
          -2 * (P₁ + P₂) / 9 - 3 / 2 * ((Q₁ + Q₂) ^ 2 / (P₁ + P₂) ^ 2) := by
        field_simp
        ring
      have hm : 0 ≤ P₁ * P₂ := mul_nonneg_of_nonpos_of_nonpos hP₁ hP₂
      have key : (Q₁ + Q₂) ^ 2 / (P₁ + P₂) ^ 2 ≤ Q₁ ^ 2 / P₁ ^ 2 + Q₂ ^ 2 / P₂ ^ 2 := by
        have s₁ : 0 < P₁ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h₁.ne).symm
        have s₂ : 0 < P₂ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h₂.ne).symm
        have s₁₂ : 0 < (P₁ + P₂) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h₁₂.ne).symm
        rw [div_add_div _ _ s₁.ne' s₂.ne', div_le_div_iff₀ s₁₂ (mul_pos s₁ s₂)]
        nlinarith [sq_nonneg (Q₁ * P₂ * P₂), sq_nonneg (Q₂ * P₁ * P₁),
          mul_nonneg hm (sq_nonneg (Q₁ * P₂ - Q₂ * P₁)), mul_nonneg hm (sq_nonneg (Q₁ * P₂)),
          mul_nonneg hm (sq_nonneg (Q₂ * P₁))]
      rw [e₁, e₂, e₃]
      linarith
    · have : Q₂ = 0 := by nlinarith [sq_nonneg Q₂]
      subst this
      simp
  · have : Q₁ = 0 := by nlinarith [sq_nonneg Q₁]
    subst this
    simp

/--
For real polynomials $p$ and $q$ that are monic of degree 3 and each have 3 real roots counted with
multiplicity, $1 / \Phi(p) + 1 / \Phi(q) \le 1 / \Phi(p \boxplus_3 q)$, read in the extended
nonnegative reals, where $1/0 = \infty$ and $1/\infty = 0$. Here $\Phi(p)$ (`Phi`) is $\infty$
when $p$ has a repeated real root and otherwise
$\sum_{\lambda} \bigl(\sum_{\mu \ne \lambda} 1 / (\lambda - \mu)\bigr)^2$, where $\lambda$ and
$\mu$ range over the real roots of $p$, and $p \boxplus_3 q$ is the finite additive convolution
`finiteAdditiveConvolution 3 p q`.

Source: J. Garza Vargas, N. Srivastava and Z. Stier, *The finite free Stam inequality*, Appendix B.4
of M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026, unrefereed), Theorem B.1,
https://arxiv.org/abs/2602.05192v2, which states the inequality for monic real-rooted $p$ and $q$ of
every degree $n$; this is its case $n = 3$.
-/
public theorem fourPropThree_holds : fourPropThree := by
  intro p q hpd hpr hqd hqr hp hq
  have hpd' : p.natDegree = 3 := natDegree_eq_of_degree_eq_some hpd
  have hqd' : q.natDegree = 3 := natDegree_eq_of_degree_eq_some hqd
  have hp3 : p.coeff 3 = 1 := by rw [← hpd']; exact hp.coeff_natDegree
  have hq3 : q.coeff 3 = 1 := by rw [← hqd']; exact hq.coeff_natDegree
  have h33 : p.coeff 3 * q.coeff 3 ≠ 0 := by rw [hp3, hq3, one_mul]; exact one_ne_zero
  obtain ⟨a, b, c, hpr', hpe⟩ := exists_eq_X_sub_C_mul_X_sub_C_mul_X_sub_C hp hpd' hpr
  obtain ⟨d, e, f, hqr', hqe⟩ := exists_eq_X_sub_C_mul_X_sub_C_mul_X_sub_C hq hqd' hqr
  have hrm : (finiteAdditiveConvolution 3 p q).Monic := by
    rw [Monic.def, finiteAdditiveConvolution_three, leadingCoeff_cubic h33, hp3, hq3, one_mul]
  have hrd : (finiteAdditiveConvolution 3 p q).natDegree = 3 := by
    rw [finiteAdditiveConvolution_three, natDegree_cubic h33]
  obtain ⟨gp, gp'⟩ := gaps_eq hpe
  obtain ⟨gq, gq'⟩ := gaps_eq hqe
  rw [one_div_Phi_eq_of_roots_eq_three hpr', one_div_Phi_eq_of_roots_eq_three hqr', gp, gp', gq,
    gq']
  by_cases hr3 : (finiteAdditiveConvolution 3 p q).roots.card = 3
  · obtain ⟨u, v, w, hrr, hre⟩ := exists_eq_X_sub_C_mul_X_sub_C_mul_X_sub_C hrm hrd hr3
    obtain ⟨gr, gr'⟩ := gaps_eq hre
    obtain ⟨hP, hQ⟩ := cubicP_cubicQ_finiteAdditiveConvolution_three hp3 hq3
    rw [one_div_Phi_eq_of_roots_eq_three hrr, gr, gr', hP, hQ]
    have hD₁ : 0 ≤ -4 * cubicP p ^ 3 - 27 * cubicQ p ^ 2 := by rw [← gp']; positivity
    have hD₂ : 0 ≤ -4 * cubicP q ^ 3 - 27 * cubicQ q ^ 2 := by rw [← gq']; positivity
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg zero_le_two hD₁) (sq_nonneg _))
      (div_nonneg (mul_nonneg zero_le_two hD₂) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (key_ineq hD₁ hD₂)
  · have hle : (finiteAdditiveConvolution 3 p q).roots.card ≤ 1 := by
      have h1 := card_roots' (finiteAdditiveConvolution 3 p q)
      have h2 := card_roots_ne_two hrd
      omega
    rw [Phi_eq_zero_of_card_roots_le_one hle]
    simp

end MathlibExt.Algebra.FiniteAdditiveConvolutionWanted

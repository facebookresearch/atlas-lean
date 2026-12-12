/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Vandermonde
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The determinant of the reciprocal Gaussian Pascal matrix

Row and column scalings turn each column into evaluations of a polynomial. Its degree is the
number of indices after that column. Reversing both index sets puts those degrees in ascending
order without changing the determinant. The resulting evaluation matrix factors through an
ordinary Vandermonde matrix; the leading coefficients account for the power of the indeterminate.
-/

open Matrix Finset Polynomial

namespace Matrix

/-- **Reciprocal Gaussian Pascal matrix over the rational function field.**

With $q$ indeterminate, the entry on zero-based row $i$ and column $j$ is the reciprocal of
$\binom{i+j}{j}_q$. This is an entrywise reciprocal, not a matrix inverse.

Source: H. Prodinger, *Factorizations related to the reciprocal Pascal matrix*, Turkish Journal
of Mathematics 40 (2016), 986–994, [DOI](https://doi.org/10.3906/mat-1504-30), read in
[arXiv:1502.06333v1](https://arxiv.org/pdf/1502.06333v1), §1, p. 1 (ordinary matrix) and
§3, pp. 4–5 (Gaussian coefficients and the $q$-analogues of the triangular factors). -/
@[expose] public noncomputable def qReciprocalPascal (n : ℕ) : Matrix (Fin n) (Fin n) (RatFunc ℚ) :=
  fun i j ↦ (MathlibExt.gaussBinom (RatFunc.X : RatFunc ℚ) (i.val + j.val) j.val)⁻¹

namespace QReciprocalPascal

private abbrev F := RatFunc ℚ
private noncomputable def q : F := RatFunc.X
private noncomputable def p (m : ℕ) : F := MathlibExt.qPochFin q m
private noncomputable def f {n : ℕ} (j : Fin n) : F[X] :=
  ∏ h ∈ Finset.Ioi j, (1 + C (q ^ h.val) * Polynomial.X)
private noncomputable def S (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  fun i j ↦ (f j).eval (-(q ^ i.val))
private noncomputable def V (n : ℕ) : F := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (q ^ j.val - q ^ i.val)
private noncomputable def E (n : ℕ) : ℕ := ∑ i : Fin n, i.val ^ 2

private lemma q_ne_zero : q ≠ 0 := RatFunc.X_ne_zero

private lemma q_pow_injective : Function.Injective (fun t : ℕ ↦ q ^ t) := by
  intro i j hij
  have h : (X : ℚ[X]) ^ i = X ^ j := by
    apply RatFunc.algebraMap_injective ℚ
    simpa only [map_pow, RatFunc.algebraMap_X, q] using hij
  simpa only [natDegree_X_pow] using congrArg natDegree h

private lemma poch_ne_zero (t : ℕ) : p t ≠ 0 := by
  unfold p MathlibExt.qPochFin
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  simpa only [pow_zero] using q_pow_injective.ne (Nat.zero_ne_add_one i)

private lemma vand_ne_zero (n : ℕ) : V n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (q_pow_injective.ne (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)).ne')

/- Evaluating the tail polynomial supplies exactly the remaining q-Pochhammer factors. -/
private theorem eval_tail {n : ℕ} (i j : Fin n) :
    p (i.val + (n - 1)) = p (i.val + j.val) * S n i j := by
  have tail : S n i j = ∏ h ∈ Ico (j.val + 1) n, (1 - q ^ (i.val + h)) := by
    calc
      S n i j = ∏ h ∈ Ioi j, (1 - q ^ (i.val + h.val)) := by
        simp [S, f, eval_prod, pow_add, sub_eq_add_neg, mul_comm]
      _ = ∏ h ∈ (Ioi j).map Fin.valEmbedding, (1 - q ^ (i.val + h)) := by
        rw [prod_map]; rfl
      _ = _ := by rw [Fin.map_valEmbedding_Ioi, ← Ico_succ_left_eq_Ioo]; rfl
  have len : i.val + (n - 1) = (i.val + j.val) + (n - (j.val + 1)) := by
    omega
  rw [tail, prod_Ico_eq_prod_range, len, p, MathlibExt.qPochFin, prod_range_add]
  congr 1
  apply prod_congr rfl
  intro k _
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/- Each factor contributes its slope to the leading coefficient of the tail. -/
private theorem tail_lc {n : ℕ} (j : Fin n) (hq : q ≠ 0) :
    (f j).leadingCoeff = q ^ (∑ h ∈ Ioi j, h.val) := by
  rw [f, leadingCoeff_prod, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun h _ ↦ ?_
  simpa only [map_one, add_comm] using
    (leadingCoeff_linear (b := (1 : F)) (pow_ne_zero h.val hq))

/- The tail after the reversed index contains exactly `j.val` linear factors. -/
private theorem tail_degree {n : ℕ} (j : Fin n) (hq : q ≠ 0) :
    (f j.rev).natDegree = j.val := by
  rw [f, natDegree_prod']
  · simp [hq, Fin.card_Ioi, Fin.val_rev]
    omega
  · rw [← leadingCoeff_prod]
    change (f j.rev).leadingCoeff ≠ 0
    rw [tail_lc _ hq]
    exact pow_ne_zero _ hq

/- Evaluating one polynomial of each degree gives the Vandermonde determinant
multiplied by the product of the leading coefficients. -/
private theorem det_evaluation {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (g : Fin n → Polynomial K) (hd : ∀ j, (g j).natDegree = j.val) :
    (Matrix.of (fun i j ↦ (g j).eval (x i))).det =
      (Matrix.vandermonde x).det * ∏ j, (g j).leadingCoeff := by
  have hle (j : Fin n) : (g j).natDegree ≤ j.val := (hd j).le
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x g hle,
    Matrix.det_mul,
    Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular g hle)]
  simp only [Matrix.of_apply, ← hd, Polynomial.coeff_natDegree]

/- Negation and reversal together preserve the Vandermonde product. -/
private theorem reverse_vandermonde (n : ℕ) :
    (Matrix.vandermonde (fun i : Fin n ↦ -(q ^ i.rev.val))).det = V n := by
  rw [Matrix.det_vandermonde, V]
  calc
    _ = ∏ i : Fin n, ∏ j ∈ Iio i, (q ^ i.val - q ^ j.val) := by
      refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
      refine Finset.prod_equiv Fin.revPerm (fun j ↦ ?_) (fun j _ ↦ ?_)
      · change j ∈ Ioi i ↔ j.rev ∈ Iio i.rev
        simp
      · exact neg_sub_neg _ _
    _ = _ := Finset.prod_comm' fun i j ↦ by simp

/- Summing by the upper index counts `h.val` once for each index below `h`. -/
private theorem sum_tail_exponents (n : ℕ) :
    (∑ j : Fin n, ∑ h ∈ Ioi j, h.val) = E n := by
  calc
    _ = ∑ h : Fin n, ∑ _j ∈ Iio h, h.val := Finset.sum_comm' fun j h ↦ by simp
    _ = E n := by simp [E, Fin.card_Iio, pow_two]

private theorem scaled_det (n : ℕ) : (S n).det = q ^ E n * V n := by
  let x (i : Fin n) := -(q ^ i.rev.val)
  let g (j : Fin n) := f j.rev
  have hr : (S n).submatrix Fin.revPerm Fin.revPerm = Matrix.of (fun i j ↦ (g j).eval (x i)) := rfl
  have hp : (∏ j, (g j).leadingCoeff) = q ^ E n := calc
    _ = ∏ j : Fin n, (f j).leadingCoeff := Equiv.prod_comp Fin.revPerm _
    _ = q ^ (∑ j : Fin n, ∑ h ∈ Ioi j, h.val) := by
      simp only [fun j ↦ tail_lc j q_ne_zero, Finset.prod_pow_eq_pow_sum]
    _ = _ := by rw [sum_tail_exponents]
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm (S n), hr,
    det_evaluation x g (fun j ↦ tail_degree j q_ne_zero), reverse_vandermonde, hp, mul_comm]

/- Undo the two diagonal scalings to get the original determinant. -/
private theorem unscale_det (n : ℕ) (hp : ∀ m, p m ≠ 0)
    (htail : ∀ i j : Fin n, p (i.val + (n - 1)) = p (i.val + j.val) * S n i j)
    (hs : (S n).det = q ^ E n * V n) :
    (qReciprocalPascal n).det =
      q ^ E n * V n * ∏ i : Fin n, (p i.val) ^ 2 / p (i.val + (n - 1)) := by
  have hscale : qReciprocalPascal n =
      diagonal (fun i : Fin n ↦ p i.val / p (i.val + (n - 1))) * S n *
      diagonal (fun j : Fin n ↦ p j.val) := by
    ext i j
    have hg : MathlibExt.gaussBinom q (i.val + j.val) j.val =
        p (i.val + j.val) / (p j.val * p i.val) := by
      apply (eq_div_iff (mul_ne_zero (hp _) (hp _))).2
      simpa only [p, Nat.add_sub_cancel, mul_assoc] using
        MathlibExt.gaussBinom_mul_qPochFin_mul_qPochFin q (i.val + j.val) j.val (by omega)
    rw [mul_diagonal, diagonal_mul]
    change (MathlibExt.gaussBinom q (i.val + j.val) j.val)⁻¹ = _
    rw [hg, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (hp _) (hp _), htail i j]
    ring
  rw [hscale, det_mul, det_mul, det_diagonal, det_diagonal, hs, mul_comm _ (q ^ E n * V n),
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [div_mul_eq_mul_div, pow_two]

/-- **Vandermonde product for the reciprocal Gaussian Pascal determinant.**

Put $p_m=\prod_{h=1}^m(1-q^h)$. For an $n\times n$ reciprocal Gaussian Pascal matrix $R$,
$$\det R=q^{\sum_{j=0}^{n-1}j^2}\prod_{0\le i<j<n}(q^j-q^i)
\prod_{i=0}^{n-1}\frac{p_i^2}{p_{i+n-1}}.$$
In particular $R$ is nonsingular over $\mathbb Q(q)$. The empty product is one.

Source: H. Prodinger, *Factorizations related to the reciprocal Pascal matrix*, Turkish Journal
of Mathematics 40 (2016), 986–994, [DOI](https://doi.org/10.3906/mat-1504-30), read in
[arXiv:1502.06333v1, §3, pp. 4–5](https://arxiv.org/pdf/1502.06333v1#page=4). Prodinger gives
the $q$-analogues of the LU factors. The displayed determinant product over $\mathbb Q(q)$
and its nonvanishing, including the empty case, are proved here. -/
public theorem det_product (n : ℕ) :
    let q : RatFunc ℚ := RatFunc.X
    let p := MathlibExt.qPochFin q
    (qReciprocalPascal n).det = q ^ (∑ h : Fin n, h.val ^ 2) *
      (∏ i : Fin n, ∏ j ∈ Ioi i, (q ^ j.val - q ^ i.val)) *
      (∏ i : Fin n, (p i.val) ^ 2 / p (i.val + (n - 1))) ∧ (qReciprocalPascal n).det ≠ 0 := by
  have hdet := unscale_det n poch_ne_zero eval_tail (scaled_det n)
  refine ⟨hdet, ?_⟩
  rw [hdet]
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ q_ne_zero) (vand_ne_zero n))
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (pow_ne_zero _ (poch_ne_zero _))
    (poch_ne_zero _)

end QReciprocalPascal

end Matrix

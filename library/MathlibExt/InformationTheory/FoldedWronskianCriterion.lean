/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.Algebra.Polynomial.FoldedWronskian

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Folded and classical Wronskian criteria

This module proves the degree-bounded folded and classical Wronskian criteria.

## Main results

* `Polynomial.foldedWronskian_criterion`: the folded criterion when the folding element has
  order greater than the degree bound, and the classical criterion when that bound is at most
  the characteristic of the finite field.

## References

* V. Guruswami and S. Kopparty, [*Explicit Subspace
  Designs*](https://www.math.utoronto.ca/~swastik/subspace-designs.pdf), March 2013, Lemmas 10
  and 12.
* M. A. Forbes and V. Guruswami, [*Dimension Expanders via Rank
  Condensers*](https://arxiv.org/pdf/1411.7455v1), arXiv:1411.7455v1 (2014), Construction 2.7 and
  Proposition 6.2.
* A. Bostan and P. Dumas, [*Wronskians and Linear
  Independence*](https://arxiv.org/pdf/1301.6598v1), January 24, 2013, discussion following
  Theorem 2.
-/

public section

namespace Polynomial

private theorem coeff_prod_degreeBound {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R[X]) (d : ι → ℕ) (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    rw [coeff_mul_add_eq_of_natDegree_le (hd a (Finset.mem_insert_self a s))
      ((natDegree_prod_le s f).trans (Finset.sum_le_sum fun i hi =>
        hd i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))]

private theorem coeff_det_degreeBound {R : Type*} [CommRing R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) R[X]) (d : Fin r → ℕ)
    (hd : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.coeff (∑ j, d j) = Matrix.det (Matrix.of fun i j => (A i j).coeff (d j)) := by
  classical
  simp only [Matrix.det_apply, finsetSum_coeff, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_prod_degreeBound Finset.univ (fun j => A (σ j) j) d]
  exact fun j _ => hd (σ j) j

private theorem foldedWronskian_ne_zero_of_injective_degrees {F : Type*} [Field F] {r k : ℕ}
    (f : Fin r → F[X]) (hd : ∀ j, (f j).natDegree < k) (hn : ∀ j, f j ≠ 0)
    (hi : Function.Injective fun j => (f j).natDegree) (γ : Fˣ) (hγ : k < orderOf γ) :
    foldedWronskian γ f ≠ 0 := by
  classical
  let v : Fin r → F := fun j => (γ : F) ^ (f j).natDegree
  have hv : Function.Injective v := by
    intro i j hij
    apply hi
    apply pow_injOn_Iio_orderOf ((hd i).trans hγ) ((hd j).trans hγ)
    apply Units.ext
    simpa [v] using hij
  have hV : (Matrix.vandermonde v).det ≠ 0 :=
    (Matrix.det_vandermonde_ne_zero_iff).2 hv
  have hcoeff := coeff_det_degreeBound
    (Matrix.of fun i j : Fin r => (f j).comp (C ((γ : F) ^ (i : ℕ)) * X))
    (fun j => (f j).natDegree) (fun i j =>
      natDegree_comp_le.trans (by simp))
  have heq : (Matrix.of fun i j : Fin r =>
      ((f j).comp (C ((γ : F) ^ (i : ℕ)) * X)).coeff (f j).natDegree) =
      (Matrix.of fun i j : Fin r => (f i).leadingCoeff *
        Matrix.vandermonde v i j).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, comp_C_mul_X_coeff, coeff_natDegree,
      Matrix.vandermonde_apply, v, ← pow_mul, Nat.mul_comm]
  simp only [Matrix.of_apply] at hcoeff
  rw [heq, Matrix.det_transpose, Matrix.det_mul_column] at hcoeff
  intro hz
  have hzero : (∏ j, (f j).leadingCoeff) * (Matrix.vandermonde v).det = 0 := by
    rw [← hcoeff]
    change (foldedWronskian γ f).coeff _ = 0
    rw [hz, coeff_zero]
  exact (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ =>
    leadingCoeff_ne_zero.mpr (hn j)) hV) hzero

private theorem padded_derivative_natDegree_le {F : Type*} [Field F] (p : F[X]) (i : ℕ) :
    ((derivative^[i] p) * X ^ i).natDegree ≤ p.natDegree := by
  by_cases hi : i ≤ p.natDegree
  · calc
      ((derivative^[i] p) * X ^ i).natDegree ≤ (derivative^[i] p).natDegree + i := by
        simpa using (natDegree_mul_le (p := derivative^[i] p) (q := (X : F[X]) ^ i))
      _ ≤ p.natDegree - i + i := Nat.add_le_add_right (natDegree_iterate_derivative p i) i
      _ = p.natDegree := Nat.sub_add_cancel hi
  · rw [iterate_derivative_eq_zero (lt_of_not_ge hi), zero_mul, natDegree_zero]
    exact Nat.zero_le _

private theorem padded_derivative_coeff {F : Type*} [Field F] (p : F[X]) (i d : ℕ) :
    ((derivative^[i] p) * X ^ i).coeff d = p.coeff d * (d.descFactorial i : F) := by
  rw [coeff_mul_X_pow']
  split_ifs with hi
  · rw [coeff_iterate_derivative, Nat.sub_add_cancel hi]
    simp [nsmul_eq_mul, mul_comm]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hi), Nat.cast_zero, mul_zero]

private theorem polynomialWronskian_ne_zero_of_injective_degrees {F : Type*} [Field F]
    {r k : ℕ} (f : Fin r → F[X]) (hd : ∀ j, (f j).natDegree < k) (hn : ∀ j, f j ≠ 0)
    (hi : Function.Injective fun j => (f j).natDegree) (hk : k ≤ ringChar F) :
    MetaMathlibExt.polynomialWronskian f ≠ 0 := by
  classical
  let v : Fin r → F := fun j => ((f j).natDegree : F)
  have hv : Function.Injective v := by
    intro i j hij
    exact hi (CharP.natCast_injOn_Iio F (ringChar F) ((hd i).trans_le hk)
      ((hd j).trans_le hk) hij)
  have hV : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hv
  have hfall := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun i : Fin r => descPochhammer F (i : ℕ))
    (fun i => descPochhammer_natDegree F (i : ℕ))
    (fun i => monic_descPochhammer F (i : ℕ))
  let T : Matrix (Fin r) (Fin r) F := Matrix.of fun i j =>
    (descPochhammer F (j : ℕ)).eval (v i)
  change (Matrix.vandermonde v).det = T.det at hfall
  let B : Matrix (Fin r) (Fin r) F[X] := Matrix.of fun i j =>
    (derivativeFinsupp (f j)) (i : ℕ) * X ^ (i : ℕ)
  have hcoeff := coeff_det_degreeBound B (fun j => (f j).natDegree)
    (fun i j => by simpa [B] using padded_derivative_natDegree_le (f j) (i : ℕ))
  have heq : (Matrix.of fun i j : Fin r => (B i j).coeff (f j).natDegree) =
      (Matrix.of fun i j : Fin r => (f i).leadingCoeff *
        T i j).transpose := by
    ext i j
    simp only [B, Matrix.of_apply, Matrix.transpose_apply, derivativeFinsupp_apply_apply,
      padded_derivative_coeff, coeff_natDegree, T, Matrix.of_apply, v,
      descPochhammer_eval_eq_descFactorial]
  rw [heq, Matrix.det_transpose, Matrix.det_mul_column, ← hfall] at hcoeff
  have hB : B.det = (∏ i : Fin r, (X : F[X]) ^ (i : ℕ)) *
      MetaMathlibExt.polynomialWronskian f := by
    change B.det = (∏ i : Fin r, (X : F[X]) ^ (i : ℕ)) *
      (Matrix.of fun i j : Fin r => (derivativeFinsupp (f i)) (j : ℕ)).det
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin r =>
      (derivativeFinsupp (f i)) (j : ℕ)), ← Matrix.det_mul_column]
    congr 1
    ext i j
    simp [B, mul_comm]
  intro hz
  have hzero : (∏ j, (f j).leadingCoeff) * (Matrix.vandermonde v).det = 0 := by
    rw [← hcoeff, hB, hz, mul_zero, coeff_zero]
  exact (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ =>
    leadingCoeff_ne_zero.mpr (hn j)) hV) hzero

private theorem linearIndependent_update_sub {F : Type*} [Field F] {r : ℕ}
    {f : Fin r → F[X]} (hf : LinearIndependent F f) {a b : Fin r} (hab : a ≠ b) (c : F) :
    LinearIndependent F (Function.update f a (f a - c • f b)) := by
  classical
  apply hf.update
  refine ⟨1, by simp, Finsupp.single a 1 - Finsupp.single b c, by simp [hab], ?_⟩
  simp

private theorem foldedWronskian_update_sub {F : Type*} [Field F] {r : ℕ}
    (f : Fin r → F[X]) {a b : Fin r} (hab : a ≠ b) (c : F) (γ : Fˣ) :
    foldedWronskian γ (Function.update f a (f a - c • f b)) = foldedWronskian γ f := by
  classical
  let A : Matrix (Fin r) (Fin r) F[X] :=
    Matrix.of fun i j => (f j).comp (C ((γ : F) ^ (i : ℕ)) * X)
  change Matrix.det _ = A.det
  rw [← Matrix.det_updateCol_add_smul_self A hab (C (-c))]
  congr 1
  ext i j
  by_cases h : j = a
  · subst j
    simp [A, smul_eq_C_mul, sub_eq_add_neg]
  · simp [A, h, Matrix.updateCol_ne]

private theorem update_sub_natDegree_lt {F : Type*} [Field F] {r : ℕ}
    {f : Fin r → F[X]} (hf : LinearIndependent F f) {a b : Fin r} (hab : a ≠ b)
    (hd : (f a).natDegree = (f b).natDegree) :
    (f a - ((f a).leadingCoeff / (f b).leadingCoeff) • f b).natDegree < (f a).natDegree := by
  have ha := leadingCoeff_ne_zero.mpr (hf.ne_zero a)
  have hb := leadingCoeff_ne_zero.mpr (hf.ne_zero b)
  have hc : (f a).leadingCoeff / (f b).leadingCoeff ≠ 0 := div_ne_zero ha hb
  apply natDegree_lt_natDegree
    (by simpa using (linearIndependent_update_sub hf hab
      ((f a).leadingCoeff / (f b).leadingCoeff)).ne_zero a)
  apply degree_sub_lt_left
  · simp [smul_eq_C_mul, hc, degree_eq_natDegree (hf.ne_zero a),
      degree_eq_natDegree (hf.ne_zero b), hd]
  · exact hf.ne_zero a
  · simp [smul_eq_C_mul, div_mul_cancel₀ _ hb]

private theorem wronskian_property_of_injective_degrees {F : Type*} [Field F] {r k : ℕ}
    (P : (Fin r → F[X]) → Prop)
    (hdistinct : ∀ f : Fin r → F[X], (∀ j, (f j).natDegree < k) →
      LinearIndependent F f → (Function.Injective fun j => (f j).natDegree) → P f)
    (hsub : ∀ (f : Fin r → F[X]) {a b : Fin r}, a ≠ b → ∀ c : F,
      P (Function.update f a (f a - c • f b)) → P f)
    (f : Fin r → F[X]) (hd : ∀ j, (f j).natDegree < k) (hf : LinearIndependent F f) : P f := by
  classical
  generalize hN : (∑ j, (f j).natDegree) = N
  induction N using Nat.strong_induction_on generalizing f with
  | ind N ih =>
    by_cases hi : Function.Injective fun j => (f j).natDegree
    · exact hdistinct f hd hf hi
    · simp only [Function.Injective, not_forall] at hi
      obtain ⟨a, b, habdeg, hab⟩ := hi
      let c := (f a).leadingCoeff / (f b).leadingCoeff
      let g := Function.update f a (f a - c • f b)
      have hgli : LinearIndependent F g := linearIndependent_update_sub hf hab c
      have hga : (g a).natDegree < (f a).natDegree := by
        simpa [g, c] using update_sub_natDegree_lt hf hab habdeg
      have hgle : ∀ j, (g j).natDegree ≤ (f j).natDegree := by
        intro j
        by_cases hj : j = a
        · subst j
          exact hga.le
        · simp [g, hj]
      have hgs : (∑ j, (g j).natDegree) < N := by
        rw [← hN]
        exact Finset.sum_lt_sum (fun j _ => hgle j) ⟨a, Finset.mem_univ a, hga⟩
      have hgn := ih _ hgs g (fun j => (hgle j).trans_lt (hd j)) hgli rfl
      exact hsub f hab c hgn

private theorem polynomialWronskian_update_sub {F : Type*} [Field F] {r : ℕ}
    (f : Fin r → F[X]) {a b : Fin r} (hab : a ≠ b) (c : F) :
    MetaMathlibExt.polynomialWronskian (Function.update f a (f a - c • f b)) =
      MetaMathlibExt.polynomialWronskian f := by
  classical
  let A : Matrix (Fin r) (Fin r) F[X] :=
    Matrix.of fun i j => (derivativeFinsupp (f i)) (j : ℕ)
  change Matrix.det _ = A.det
  rw [← Matrix.det_updateRow_add_smul_self A hab (C (-c))]
  congr 1
  ext i j
  by_cases h : i = a
  · subst i
    simp [A, smul_eq_C_mul, sub_eq_add_neg]
  · simp [A, h, Matrix.updateRow_ne]

/-- **Folded and classical Wronskian criteria.** Let $f_1,\ldots,f_r$ be polynomials of degree
less than $k$ over a finite field $F$, allowing the zero polynomial. For every nonzero $γ$ of
multiplicative order greater than $k$, the family is linearly independent over $F$ exactly when
the polynomial determinant with entries $f_j(γ^i X)$, $0 ≤ i < r$, is nonzero. If the
characteristic is at least $k$, the same criterion uses the ordinary derivatives of orders
$0,\ldots,r-1$ instead. Both empty determinants are one.

Source: V. Guruswami and S. Kopparty, [*Explicit Subspace
Designs*](https://www.math.utoronto.ca/~swastik/subspace-designs.pdf), March 2013, Lemmas 10
and 12. For polynomials of degree below $m$, Lemma 10 states the ordinary criterion when $m$ is
strictly smaller than the characteristic, and Lemma 12 states the folded criterion when $m<q$
and the folding element generates the multiplicative group of the field of size $q$. The
ordinary boundary $k=\operatorname{char}(F)$ and the empty family are included in the statement
requested here.

Source: M. A. Forbes and V. Guruswami, [*Dimension Expanders via Rank
Condensers*](https://arxiv.org/pdf/1411.7455v1), arXiv:1411.7455v1 (2014), Construction 2.7 and
Proposition 6.2. They use order at least $n$ and show that the folded matrix of independent
degree-below-$n$ polynomials has nonzero determinant. Here the requested equivalence uses the
stricter order hypothesis $k<\operatorname{ord}(\gamma)$.

Source: A. Bostan and P. Dumas, [*Wronskians and Linear
Independence*](https://arxiv.org/pdf/1301.6598v1), January 24, 2013, discussion following
Theorem 2, for the positive-characteristic criterion over the field of constants. -/
@[nolint unusedArguments] -- `[Finite F]` keeps the retired `WantedExt` statement unchanged.
public theorem foldedWronskian_criterion {F : Type*} [Field F] [Finite F] {r k : ℕ}
    (f : Fin r → F[X]) (hd : ∀ j, (f j).degree < k) :
    (∀ γ : Fˣ, k < orderOf γ → (LinearIndependent F f ↔ foldedWronskian γ f ≠ 0)) ∧
      (k ≤ ringChar F → (LinearIndependent F f ↔ MetaMathlibExt.polynomialWronskian f ≠ 0)) := by
  constructor
  · intro γ hγ
    constructor
    · intro hf
      apply wronskian_property_of_injective_degrees
        (fun g => foldedWronskian γ g ≠ 0) ?_ ?_ f
        (fun j => (natDegree_lt_iff_degree_lt (hf.ne_zero j)).2 (hd j)) hf
      · intro g hg hgi hi
        exact foldedWronskian_ne_zero_of_injective_degrees g hg hgi.ne_zero hi γ hγ
      · intro g a b hab c h
        simpa only [foldedWronskian_update_sub g hab c γ] using h
    · exact linearIndependent_of_foldedWronskian_ne_zero γ f
  · intro hk
    constructor
    · intro hf
      apply wronskian_property_of_injective_degrees
        (fun g => MetaMathlibExt.polynomialWronskian g ≠ 0) ?_ ?_ f
        (fun j => (natDegree_lt_iff_degree_lt (hf.ne_zero j)).2 (hd j)) hf
      · intro g hg hgi hi
        exact polynomialWronskian_ne_zero_of_injective_degrees g hg hgi.ne_zero hi hk
      · intro g a b hab c h
        simpa only [polynomialWronskian_update_sub g hab c] using h
    · exact linearIndependent_of_polynomialWronskian_ne_zero f

end Polynomial

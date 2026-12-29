/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting polynomial matrices in row-wise Hermite shape

In each row, the entries to the left of the monic diagonal pivot are reduced modulo that pivot.
Once the pivot degrees are fixed, all polynomial coefficients below the degree bounds can be
chosen freely. Splitting degree profiles at the first row gives the Gaussian Pascal recurrence.
-/

namespace Matrix

open Polynomial

/-- **Polynomial Hermite shape.** The matrix is lower triangular with monic diagonal pivots.
In each row, every entry strictly to the left of the pivot has degree less than that pivot.

Source: J. Lieb, *The Probability of Primeness for Specially Structured Polynomial Matrices over
Finite Fields with Applications to Linear Systems and Convolutional Codes*, Mathematics of Control,
Signals, and Systems 29 (2017), Art. 8, [DOI](https://doi.org/10.1007/s00498-017-0191-z), read in
[arXiv:1609.02310v2](https://arxiv.org/pdf/1609.02310v2#page=5), Definition 2.10(a), pp. 5–6,
for the triangular shape, monic pivots and degree bounds in each row. Definition 2.16, p. 7,
introduces the counting family and pivot-degree notation. The shape predicate over an arbitrary
semiring is defined here. -/
@[expose] public def IsPolynomialRowHermite {K : Type*} [Semiring K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K[X]) : Prop :=
  A.IsLowerTriangular ∧ (∀ j, (A j j).Monic) ∧ ∀ i j, j < i → (A i j).degree < (A i i).degree

namespace PolynomialHermite

variable {K : Type*} [Field K] {m : ℕ}

private abbrev Pivot (K : Type*) [Field K] (k : ℕ) := {p : K[X] // p.Monic ∧ p.natDegree = k}
private abbrev Rows (K : Type*) [Field K] {m : ℕ} (d : Fin m → ℕ) :=
  (i : Fin m) → Pivot K (d i) × (Fin i.val → degreeLT K (d i))
private abbrev Fiber (K : Type*) [Field K] {m : ℕ} (d : Fin m → ℕ) :=
  {A : Matrix (Fin m) (Fin m) K[X] // A.IsPolynomialRowHermite ∧ ∀ i, (A i i).natDegree = d i}

private noncomputable def assemble {d : Fin m → ℕ} (w : Rows K d) : Matrix (Fin m) (Fin m) K[X] :=
  Matrix.of fun i j => if h : j < i then ((w i).2 ⟨j.val, h⟩).val
    else if j = i then (w i).1.val else 0

private theorem pivot_assemble {d : Fin m → ℕ} (w : Rows K d) (i : Fin m) :
    assemble w i i = (w i).1.val := by simp [assemble]

private theorem shape {d : Fin m → ℕ} (w : Rows K d) : (assemble w).IsPolynomialRowHermite := by
  refine ⟨?_, fun i => (pivot_assemble w i) ▸ (w i).1.prop.1, ?_⟩
  · intro i j h; change i < j at h; simp [assemble, not_lt.mpr h.le, h.ne']
  · intro i j h; rw [pivot_assemble, degree_eq_natDegree (w i).1.prop.1.ne_zero, (w i).1.prop.2]
    simpa [assemble, h] using mem_degreeLT.mp ((w i).2 ⟨j.val, h⟩).prop

private noncomputable def rowsEquiv (d : Fin m → ℕ) : Fiber K d ≃ Rows K d where
  toFun A i := (⟨A.val i i, A.prop.1.2.1 i, A.prop.2 i⟩, fun j =>
    ⟨A.val i ⟨j.val, lt_trans j.isLt i.isLt⟩, mem_degreeLT.mpr (by
      rw [← A.prop.2 i, ← degree_eq_natDegree (A.prop.1.2.1 i).ne_zero]
      apply A.prop.1.2.2; exact j.isLt)⟩)
  invFun w := ⟨assemble w, shape w, fun i => (pivot_assemble w i) ▸ (w i).1.prop.2⟩
  left_inv A := by
    apply Subtype.ext; ext i j
    by_cases h : j < i
    · simp [assemble, h]
    · by_cases he : j = i
      · subst j; simp [assemble]
      · have lt : i < j := lt_of_le_of_ne (not_lt.mp h) (Ne.symm he)
        simp [assemble, h, he, A.prop.1.1 (show OrderDual.toDual j < OrderDual.toDual i from lt)]
  right_inv w := by
    funext i; apply Prod.ext
    · apply Subtype.ext; exact pivot_assemble w i
    · funext j; apply Subtype.ext; simp [assemble, show (⟨j.val, j.isLt.trans i.isLt⟩ : Fin m) < i
          from j.isLt]

private theorem fiber_count (K : Type*) [Field K] (d : Fin m → ℕ) :
    Nat.card (Fiber K d) = Nat.card K ^ ∑ i, (i.val + 1) * d i := by
  classical
  have h (k : ℕ) : Nat.card (degreeLT K k) = Nat.card K ^ k := by
    rw [Nat.card_congr (degreeLTEquiv K k).toEquiv, Nat.card_fun, Nat.card_fin]
  rw [Nat.card_congr (rowsEquiv (K := K) d), Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl; intro i _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_congr (monicEquivDegreeLT (R := K) _), h,
    ← pow_mul, ← pow_add]; congr 1; ring

private abbrev Profile (m n : ℕ) := ↥(Finset.Nat.antidiagonalTuple m n)
private theorem total {m n : ℕ} (d : Profile m n) : ∑ i, d.val i = n :=
  Finset.Nat.mem_antidiagonalTuple.mp d.prop
private def wt {m : ℕ} (d : Fin m → ℕ) := ∑ i, i.val * d i
private def W (q m n : ℕ) := ∑ d : Profile m n, q ^ wt d.val

private theorem sum_profiles (q m n : ℕ) : W q m n =
    ∑ d ∈ Finset.Nat.antidiagonalTuple m n, q ^ wt d :=
  Finset.sum_coe_sort _ (fun d : Fin m → ℕ => q ^ wt d)

private def raise {m n : ℕ} (d : Profile (m + 1) n) : Profile (m + 1) (n + 1) :=
  ⟨Fin.cons (d.val 0 + 1) (fun i => d.val i.succ), Finset.Nat.mem_antidiagonalTuple.mpr (by
    have h := total d; rw [Fin.sum_univ_succ] at h
    rw [Fin.sum_univ_succ]; simp; omega)⟩
private def pad {m n : ℕ} (d : Profile m n) : Profile (m + 1) n :=
  ⟨Fin.cons 0 d.val, Finset.Nat.mem_antidiagonalTuple.mpr (by simp [Fin.sum_univ_succ, total d])⟩

private noncomputable def splitProfiles (m n : ℕ) : Profile (m + 1) n ⊕ Profile m (n + 1) ≃
    Profile (m + 1) (n + 1) := by
  let f := Sum.elim (@raise m n) (@pad m (n + 1))
  apply Equiv.ofBijective f
  constructor
  · rintro (a | a) (b | b) h
    · apply congrArg Sum.inl; apply Subtype.ext; funext i
      have hc (j) := congrFun (congrArg Subtype.val h) j
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f, raise] using hc 0
      · simpa [f, raise] using hc j.succ
    · have hc := congrFun (congrArg Subtype.val h) 0; simp [f, raise, pad] at hc
    · have hc := congrFun (congrArg Subtype.val h) 0; simp [f, raise, pad] at hc
    · apply congrArg Sum.inr; apply Subtype.ext; funext i
      simpa [f, pad] using congrFun (congrArg Subtype.val h) i.succ
  · intro d; have ht := total d; rw [Fin.sum_univ_succ] at ht
    by_cases hz : d.val 0 = 0
    · refine ⟨.inr ⟨fun i => d.val i.succ, Finset.Nat.mem_antidiagonalTuple.mpr (by omega)⟩, ?_⟩
      apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [f, pad, hz]
    · let a : Fin (m + 1) → ℕ := Fin.cons (d.val 0 - 1) (fun i => d.val i.succ)
      have hs : ∑ i, a i = n := by rw [Fin.sum_univ_succ]; simp [a]; omega
      refine ⟨.inl ⟨a, Finset.Nat.mem_antidiagonalTuple.mpr hs⟩, ?_⟩
      apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [f, raise, a]; omega
      · simp [f, raise, a]

private theorem wt_raise {m n : ℕ} (d : Profile (m + 1) n) : wt (raise d).val = wt d.val := by
  simp [wt, raise, Fin.sum_univ_succ]
private theorem wt_pad {m n : ℕ} (d : Profile m n) : wt (pad d).val = wt d.val + n := by
  simp [wt, pad, Fin.sum_univ_succ, add_mul, Finset.sum_add_distrib, total d]

private theorem recur (q m n : ℕ) : W q (m + 1) (n + 1) =
    W q (m + 1) n + q ^ (n + 1) * W q m (n + 1) := by
  classical
  let e := splitProfiles m n
  rw [W, ← e.sum_comp, Fintype.sum_sum_type]; change
    (∑ d : Profile (m + 1) n, q ^ wt (raise d).val) +
      (∑ d : Profile m (n + 1), q ^ wt (pad d).val) = _
  simp only [wt_raise, wt_pad, pow_add, W, Finset.mul_sum]; congr 1
  apply Finset.sum_congr rfl; intro _ _; exact Nat.mul_comm ..

private theorem weights (q m n : ℕ) : W q (m + 1) n = MathlibExt.gaussBinom q (n + m) n := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.add_zero, MathlibExt.gaussBinom_self]
    rw [sum_profiles]; simp [wt, Finset.Nat.antidiagonalTuple_one]
  | succ m ih =>
    induction n with
    | zero => rw [sum_profiles]; simp [wt, Finset.Nat.antidiagonalTuple_zero_right]
    | succ n ihn =>
      rw [recur, ihn, ih, show n + 1 + (m + 1) = (n + (m + 1)) + 1 by omega,
        MathlibExt.gaussBinom_succ_succ, show n + 1 + m = n + (m + 1) by omega]

private theorem det_deg {A : Matrix (Fin m) (Fin m) K[X]} (hA : A.IsPolynomialRowHermite) :
    A.det.natDegree = ∑ i, (A i i).natDegree := by
  rw [det_of_isLowerTriangular A hA.1, natDegree_prod_of_monic _ _ (fun i _ => hA.2.1 i)]

private abbrev DegreeFamily (K : Type*) [Field K] (m n : ℕ) :=
  {A : Matrix (Fin m) (Fin m) K[X] // A.IsPolynomialRowHermite ∧ A.det.natDegree = n}

private noncomputable def groupDegrees (K : Type*) [Field K] (m n : ℕ) :
    (Σ d : Profile m n, Fiber K d.val) ≃ DegreeFamily K m n := by
  let f (v : Σ d : Profile m n, Fiber K d.val) : DegreeFamily K m n :=
    ⟨v.2.val, v.2.prop.1, by rw [det_deg v.2.prop.1]; simp_rw [v.2.prop.2]; exact total v.1⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨d, A⟩ ⟨d', A'⟩ he
    have h : A.val = A'.val := congrArg Subtype.val he
    have h' : d = d' := Subtype.ext (funext (fun i => by rw [← A.prop.2 i, h, A'.prop.2 i]))
    subst d'; exact congrArg (Sigma.mk d) (Subtype.ext h)
  · intro A
    let d : Profile m n := ⟨fun i => (A.val i i).natDegree,
      Finset.Nat.mem_antidiagonalTuple.mpr ((det_deg A.prop.1).symm.trans A.prop.2)⟩
    exact ⟨⟨d, A.val, A.prop.1, fun _ => rfl⟩, rfl⟩

end PolynomialHermite

open PolynomialHermite

/-- **Number of polynomial Hermite matrices with given pivot degrees.** Over a finite field of
order $q$, fix the degrees $d_1,\ldots,d_m$ of the diagonal pivots in natural row order. The
number of lower-triangular Hermite matrices with this profile is $q^{\sum_{j=1}^m j d_j}$.
Each pivot is monic and the entries to its left have strictly smaller degree.

Source: J. Lieb, *The Probability of Primeness for Specially Structured Polynomial Matrices over
Finite Fields with Applications to Linear Systems and Convolutional Codes*, Mathematics of Control,
Signals, and Systems 29 (2017), Art. 8, [DOI](https://doi.org/10.1007/s00498-017-0191-z), read in
[arXiv:1609.02310v2](https://arxiv.org/pdf/1609.02310v2#page=8), Lemma 2.17 and proof, p. 8.
This is the single-matrix profile count, with $d_j=\kappa_{m-j+1}$ in Lieb's notation. The
empty-matrix case is proved here. -/
public theorem natCard_rowHermite_pivotDegrees (K : Type*) [Field K] [Finite K] {m : ℕ}
    (d : Fin m → ℕ) :
    let S := {A : Matrix (Fin m) (Fin m) K[X] // A.IsPolynomialRowHermite ∧
      ∀ i, (A i i).natDegree = d i}
    Finite S ∧ Nat.card S = Nat.card K ^ ∑ i, (i.val + 1) * d i := by
  have h := fiber_count K d
  refine ⟨Nat.finite_of_card_ne_zero ?_, h⟩
  rw [h]; exact pow_ne_zero _ Nat.card_pos.ne'

/-- **Number of polynomial Hermite matrices of given determinant degree.** For $m\ge1$ over a
finite field of order $q$, the number of $m\times m$ lower-triangular polynomial matrices with
monic diagonal pivots, entries left of each pivot of strictly smaller degree, and determinant of
degree $n$ is

$$q^n {n+m-1\brack n}_q.$$

This counts matrices of the specified shape, not equivalence classes.

Source: J. Lieb, *The Probability of Primeness for Specially Structured Polynomial Matrices over
Finite Fields with Applications to Linear Systems and Convolutional Codes*, Mathematics of Control,
Signals, and Systems 29 (2017), Art. 8, [DOI](https://doi.org/10.1007/s00498-017-0191-z), read in
[arXiv:1609.02310v2](https://arxiv.org/pdf/1609.02310v2#page=14), Corollary 3.3, (7), p. 14,
and Lemma 2.17, p. 8. The Gaussian binomial expression is the product in (7) rewritten using
$q$ rather than $t=1/q$. In the proof of Corollary 3.3, Lieb attributes the second equality in
(7), relating the matrix count to reachability, to the proof of Helmke, Jordan and Lieb
[6, Theorem 1]. -/
public theorem natCard_rowHermite_det_natDegree (K : Type*) [Field K] [Finite K] (m n : ℕ)
    (hm : 0 < m) :
    Nat.card {A : Matrix (Fin m) (Fin m) K[X] // A.IsPolynomialRowHermite ∧ A.det.natDegree = n} =
      Nat.card K ^ n * MathlibExt.gaussBinom (Nat.card K) (n + m - 1) n := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let q := Nat.card K
  let _ (d : Profile (m + 1) n) : Finite (Fiber K d.val) := Nat.finite_of_card_ne_zero (by
    rw [fiber_count]; exact pow_ne_zero _ Nat.card_pos.ne')
  rw [← Nat.card_congr (groupDegrees K (m + 1) n), Nat.card_sigma]
  have h (d : Profile (m + 1) n) : Nat.card (Fiber K d.val) = q ^ n * q ^ wt d.val := by
    rw [fiber_count, ← pow_add]; congr 1
    simp only [add_mul, one_mul, Finset.sum_add_distrib, total d, wt]; omega
  simp_rw [h]; rw [← Finset.mul_sum, show n + (m + 1) - 1 = n + m by omega]
  exact congrArg (q ^ n * ·) (weights q m n)

end Matrix

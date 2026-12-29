/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Continue
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Functions with given row degrees

`Graded` describes a nonzero function on square matrices that is polynomial along lines and scales
by a specified monomial under left multiplication by invertible diagonal matrices. Leading minor
monomials have this property (`graded_weight`). Over an infinite field the polynomial degree along
a shear is bounded by the degree of the changed row (`shear_poly`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row

open Polynomial Matrix Flags

variable {K : Type} [Field K] {n p : ℕ}

/-- Square matrices indexed by the first n natural numbers. -/
abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

/-- Polynomiality on each affine line. -/
def Ray (f : Mat n K → K) := ∀ A B, ∃ P : K[X], ∀ t, P.eval t = f (A + t • B)

/-- A nonzero function polynomial on affine lines with given row degrees under invertible diagonal
scaling. -/
structure Graded (w : Fin n → ℕ) (f : Mat n K → K) : Prop where
  ray : Ray f
  exists_ne : ∃ A, f A ≠ 0
  scale : ∀ (d : Fin n → K), (∀ i, d i ≠ 0) → ∀ A, f (diagonal d * A) = (∏ i, d i ^ w i) * f A

variable {f g : Mat n K → K} {w v : Fin n → ℕ}

private lemma Ray.mul (hf : Ray f) (hg : Ray g) : Ray (fun x => f x * g x) := by
  intro A B
  obtain ⟨P,hP⟩ := hf A B
  obtain ⟨Q,hQ⟩ := hg A B
  exact ⟨P*Q,fun t => by rw [eval_mul,hP,hQ]⟩

private lemma Ray.pow (hf : Ray f) (m : ℕ) : Ray (fun x => f x ^ m) := by
  intro A B
  obtain ⟨P,hP⟩ := hf A B
  exact ⟨P^m,fun t => by rw [eval_pow,hP]⟩

/-- Products add row degrees over an infinite field. -/
lemma Graded.mul [Infinite K] (hf : Graded w f) (hg : Graded v g) :
    Graded (fun i => w i + v i) (fun x => f x * g x) := by
  refine ⟨hf.ray.mul hg.ray,?_,?_⟩
  · obtain ⟨A,ha⟩ := hf.exists_ne
    obtain ⟨B,hb⟩ := hg.exists_ne
    obtain ⟨P,hP⟩ := hf.ray A (B-A)
    obtain ⟨Q,hQ⟩ := hg.ray A (B-A)
    by_contra! h
    have hzero : P*Q = 0 := by
      apply Polynomial.funext
      intro t; rw [eval_mul,hP,hQ,eval_zero]; apply h
    rcases mul_eq_zero.mp hzero with he | he
    · exact ha (by simpa [he] using (hP 0).symm)
    exact hb (by simpa [he] using (hQ 1).symm)
  intro d hd A
  simp only [hf.scale d hd,hg.scale d hd,pow_add,Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

/-- Taking a power multiplies the row degrees. -/
lemma Graded.pow (hf : Graded w f) (m : ℕ) : Graded (fun i => w i * m) (fun x => f x ^ m) := by
  obtain ⟨A,hA⟩ := hf.exists_ne
  refine ⟨hf.ray.pow m,⟨A,pow_ne_zero _ hA⟩,?_⟩
  intro d hd x
  simp only [hf.scale d hd,mul_pow,pow_mul,Finset.prod_pow]

/-- Each minor monomial is polynomial on affine lines. -/
lemma ray_weight (e : Fin n → ℕ) : Ray (weight (F := K) e) := by
  intro A B
  let G := (C (R := K)).mapMatrix A + (X : K[X]) • (C (R := K)).mapMatrix B
  refine ⟨∏ i, ((G.submatrix (fun j : Set.Iic i => j.val) (fun j : Set.Iic i => j.val)).det)^e i,?_⟩
  intro t
  rw [← Jet.weight_map]
  congr 1
  ext i j
  change eval t (C (A i j) + X * C (B i j)) = A i j + t * B i j
  rw [eval_add,eval_C,eval_mul,eval_X,eval_C]

/-- Multiplicity of each diagonal entry in the highest monomial. -/
def counts (e : Fin n → ℕ) (i : Fin n) := ∑ k : Fin n, if i ≤ k then e k else 0

/-- The leading minor monomial has row degrees given by the cut counts. -/
lemma graded_weight (e : Fin n → ℕ) : Graded (counts e) (weight (F := K) e) := by
  classical
  refine ⟨ray_weight e,⟨1,by simp [weight,front_one]⟩,?_⟩
  intro d _ A
  have he : weight e (diagonal d) = ∏ i, d i ^ counts e i := by
    simp only [weight,counts,←Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm (f := fun i k => d i ^ (if i ≤ k then e k else 0))]
    apply Finset.prod_congr rfl
    intro k _
    let b : Set.Iic k → Fin n := Subtype.val
    have hd : ((diagonal d).submatrix b b).IsUpperTriangular := by
      intro i j hij; exact Matrix.diagonal_apply_ne _ (ne_of_gt (show j.val < i.val from hij))
    rw [front_eq,det_of_isUpperTriangular hd,← Finset.prod_pow]
    refine Fintype.prod_of_injective b Subtype.val_injective _ _ ?_ ?_
    · intro i hi; rw [ite_eq_right (show ¬i ≤ k from fun h => hi ⟨⟨i,h⟩,rfl⟩),pow_zero]
    intro i; rw [submatrix_apply,diagonal_apply_eq,ite_eq_left (show b i ≤ k from i.2)]
  have ht : (diagonal d).IsUpperTriangular := by
    intro i j hij; exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  rw [← Jet.weight_transpose, transpose_mul,diagonal_transpose,Jet.weight_upper _ _ _ ht,
    Jet.weight_transpose,he,mul_comm]

private lemma eval_ext [Infinite K] (P Q : K[X]) (h : ∀ t : K, t ≠ 0 → P.eval t = Q.eval t) :
    P = Q := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
  intro t ht; exact h t ht.2

private lemma degree_reciprocal [Infinite K] (P Q : K[X]) (m : ℕ)
    (h : ∀ t : K, t ≠ 0 → Q.eval t = t ^ m * P.eval t⁻¹) : P.natDegree ≤ m := by
  by_contra! hv
  have he : X^(P.natDegree-m) * Q = P.reverse := by
    apply eval_ext
    intro t ht
    let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
    have hr := eval₂_reverse_mul_pow (RingHom.id K) (t⁻¹) P
    rw [invOf_eq_inv,inv_inv] at hr
    change eval t P.reverse * t⁻¹ ^ P.natDegree = eval t⁻¹ P at hr
    rw [eval_mul,eval_pow,eval_X,h _ ht,← mul_assoc,← pow_add,Nat.sub_add_cancel hv.le]
    rw [← hr,inv_pow,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ ht),mul_one]
  have h0 := congrArg (fun Q : K[X] => Q.eval 0) he
  change eval 0 _ = eval 0 _ at h0
  rw [eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul,
    ← coeff_zero_eq_eval_zero,coeff_zero_reverse] at h0
  have hp : P = 0 := leadingCoeff_eq_zero.mp h0.symm
  simp [hp] at hv

private lemma scale_row (hf : Graded w f) (i : Fin n) (a : K) (ha : a ≠ 0) (A : Mat n K) :
    f (A.updateRow i (a • A i)) = a ^ w i * f A := by
  let d (j : Fin n) := if i=j then a else 1
  have hd (j) : d j ≠ 0 := by unfold d; split <;> simp [ha]
  have hm : A.updateRow i (a • A i) = diagonal d * A := by
    ext j k; rw [diagonal_mul]
    by_cases h : j = i
    · subst j; simp [d]
    simp [d,h,Ne.symm h]
  rw [hm,hf.scale d hd]
  congr 1
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [d]
  intro j _ hj; simp [d,hj.symm]

/-- Over an infinite field, varying one row of a graded function affinely gives a polynomial of
degree at most the corresponding row degree. -/
lemma row_poly [Infinite K] (hf : Graded w f) (A : Mat n K) (i : Fin n) (x y : Fin n → K) :
    ∃ P : K[X], P.natDegree ≤ w i ∧ ∀ t, P.eval t = f (A.updateRow i (x + t • y)) := by
  have curve (u v : Fin n → K) : ∃ P : K[X], ∀ t, P.eval t = f (A.updateRow i (u + t • v)) := by
    obtain ⟨P,hP⟩ := hf.ray (A.updateRow i u) ((0 : Mat n K).updateRow i v)
    refine ⟨P,fun t => (hP t).trans (congrArg f ?_)⟩
    ext j k
    by_cases h : j = i
    · subst j; simp
    simp [h]
  obtain ⟨P,hP⟩ := curve x y
  obtain ⟨Q,hQ⟩ := curve y x
  refine ⟨P,degree_reciprocal P Q _ ?_,hP⟩
  intro t ht
  rw [hQ,hP,← scale_row hf i t ht]
  congr 1
  ext j k
  by_cases h : j = i
  · subst j; simp [smul_add,smul_smul,ht,add_comm]
  simp [h]

/-- Over an infinite field, the degree of a graded function along a shear is bounded by the degree
of the changed row. -/
lemma shear_poly [Infinite K] (hf : Graded w f) (A : Mat n K) (i j : Fin n) :
    ∃ P : K[X], P.natDegree ≤ w i ∧ ∀ t, P.eval t = f (Matrix.transvection i j t * A) := by
  obtain ⟨P,hd,h⟩ := row_poly hf A i (A i) (A j)
  refine ⟨P,hd,fun t => (h t).trans (congrArg f ?_)⟩
  ext l k
  by_cases he : l = i
  · subst l; simp
  simp [he]

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row

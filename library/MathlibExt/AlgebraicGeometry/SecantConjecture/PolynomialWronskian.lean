/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import MathlibExt.Algebra.Polynomial.Wronskian
public import MathlibExt.AlgebraicGeometry.SecantConjecture.RankOneCommutator
public import MathlibExt.AlgebraicGeometry.SecantConjecture.WronskianJets
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import MathlibExt.Algebra.Polynomial.FoldedWronskian
import MathlibExt.LinearAlgebra.Matrix.DetDerivative

/-!
# Wronskians of tuples of complex polynomials

We prove the following facts on the Wronskian `Wr f` of a tuple `f : Fin p → ℂ[X]`
(`MetaMathlibExt.polynomialWronskian`).

* `wronskian_basisChange`: a linear change of the tuple with matrix `P` multiplies the Wronskian
  by `det P`.
* `wronskian_coeff_top`: if `f a` has degree at most `e a`, then `Wr f` has degree at most
  `∑ a, e a - ∑ c < p, c`, and its coefficient in this degree is the product of the coefficients
  of `f a` in degree `e a` with the determinant of the matrix of falling factorials of the `e a`,
  which is the Vandermonde determinant of `e` (`det_descFactorial`).
* `wronskian_ne_zero`: linearly independent polynomials have a nonzero Wronskian.

A tuple `f` and a pair of matrices `(M, L)` *correspond* to each other (`CalogeroMoserPair`) if
`L * M - M * L = 1 - J` with `J` the all-ones matrix, `L` is nilpotent, and the Wronskian of the
tuple `f - b f'` is, up to a constant factor independent of `b`, `det (X + M - b (1 - b L)⁻¹)` for
all `b`. If `f` corresponds to `(M, L)`, then `f - b f'` corresponds to `(M - b (1 - b L)⁻¹, L)`
(`CalogeroMoserPair.step`).
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-- The Wronskian is the determinant of the derivatives of order less than `p`. -/
public lemma wronskian_eq_det (f : Fin p → ℂ[X]) :
    Wr f = (Matrix.of fun a c : Fin p => derivative^[(c : ℕ)] (f a)).det := rfl

/-- The tuple `f - b f'`. -/
@[expose] public def oneSubDeriv (b : ℂ) (f : Fin p → ℂ[X]) : Fin p → ℂ[X] :=
  fun a => f a - C b * derivative (f a)

/-- The values at `u` of the derivatives of the tuple `f`. -/
@[expose] public def jets (u : ℂ) (f : Fin p → ℂ[X]) : Fin p → ℕ → ℂ :=
  fun a c => (derivative^[c] (f a)).eval u

/-- The value of `Wr f` at `u` is `jetDet` of the jets of `f` at `u`. -/
public lemma wronskian_eval (f : Fin p → ℂ[X]) (u : ℂ) : (Wr f).eval u = jetDet (jets u f) := by
  rw [wronskian_eq_det, ← coe_evalRingHom, RingHom.map_det]; rfl

/-- The jets of `f - b f'` are the shifted jets of `f`. -/
public lemma jets_oneSubDeriv (b u : ℂ) (f : Fin p → ℂ[X]) :
    jets u (oneSubDeriv b f) = jetShift b (jets u f) := by
  ext a c
  simp only [jets, oneSubDeriv, jetShift]
  rw [iterate_derivative_sub, iterate_derivative_C_mul, eval_sub, eval_mul, eval_C,
    ← Function.iterate_succ_apply]

/-- The derivative of a determinant of polynomials, column by column. -/
lemma derivative_det (A : Matrix (Fin p) (Fin p) ℂ[X]) :
    derivative A.det = ∑ c, (A.updateCol c fun a => derivative (A a c)).det := by
  rw [← Matrix.det_transpose, Matrix.derivative_det_eq_sum_det_updateRow]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Matrix.det_transpose, Matrix.updateRow_transpose, Matrix.transpose_transpose]
  rfl

lemma derivative_wronskian (hp : 0 < p) (f : Fin p → ℂ[X]) :
    derivative (Wr f) = (Matrix.of fun a c : Fin p =>
      derivative^[(if (c : ℕ) + 1 = p then p else c)] (f a)).det := by
  rw [wronskian_eq_det, derivative_det, Finset.sum_eq_single (⟨p - 1, by omega⟩ : Fin p)]
  · congr 1
    ext1 a c
    rw [Matrix.updateCol_apply]
    simp only [of_apply]
    split_ifs with h h2 h3
    · subst h
      rw [← Function.iterate_succ_apply' derivative]
      congr 2
    · exfalso; subst h; simp only at h2; omega
    · exfalso; apply h; ext; simp only; omega
    · rfl
  · intro c _ hc
    have hlt : (c : ℕ) + 1 < p := by
      have : (c : ℕ) ≠ p - 1 := fun h => hc (Fin.ext h)
      have := c.isLt; omega
    apply Matrix.det_zero_of_column_eq (i := c) (j := ⟨c + 1, hlt⟩)
    · intro h; have := congrArg Fin.val h; simp at this
    · intro a
      rw [Matrix.updateCol_self, Matrix.updateCol_ne]
      · simp only [of_apply]
        rw [← Function.iterate_succ_apply' derivative]
      · intro h; have := congrArg Fin.val h; simp at this
  · simp

/-- For `p > 0`, the derivative of `Wr f` at `u` is `jetDetDeriv` of the jets of `f` at `u`. -/
public lemma derivative_wronskian_eval (hp : 0 < p) (f : Fin p → ℂ[X]) (u : ℂ) :
    (derivative (Wr f)).eval u = jetDetDeriv (jets u f) := by
  rw [derivative_wronskian hp, ← coe_evalRingHom, RingHom.map_det]; rfl

lemma oneSubDeriv_comm (b₁ b₂ : ℂ) (f : Fin p → ℂ[X]) :
    oneSubDeriv b₁ (oneSubDeriv b₂ f) = oneSubDeriv b₂ (oneSubDeriv b₁ f) := by
  ext1 a
  simp only [oneSubDeriv, derivative_sub, derivative_C_mul]
  ring

/-- **The Jacobi identity for Wronskians.** -/
lemma wronskian_jacobi (hp : 0 < p) (f : Fin p → ℂ[X]) (hf : Wr f ≠ 0) (b₁ b₂ : ℂ) :
    C (b₁ - b₂) * Wr (oneSubDeriv b₁ (oneSubDeriv b₂ f)) * Wr f =
      C b₁ * Wr (oneSubDeriv b₁ f) *
          (Wr (oneSubDeriv b₂ f) + C b₂ * derivative (Wr (oneSubDeriv b₂ f))) -
        C b₂ * Wr (oneSubDeriv b₂ f) *
          (Wr (oneSubDeriv b₁ f) + C b₁ * derivative (Wr (oneSubDeriv b₁ f))) := by
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp (?_ : Wr f * _ = 0)).resolve_left hf
  apply Polynomial.funext
  intro u
  rw [eval_mul, eval_zero, mul_eq_zero]
  by_cases hv : (Wr f).eval u = 0
  · exact Or.inl hv
  right
  rw [wronskian_eval] at hv
  have h := jetDet_jacobi hp b₁ b₂ (jets u f) hv
  simp only [eval_sub, eval_mul, eval_add, eval_C, derivative_wronskian_eval hp]
  simp only [wronskian_eval, jets_oneSubDeriv]
  linear_combination h

/-- The tuple `f` corresponds to `(M, L)` as in the module docstring, with constant factor `c`. -/
public structure CalogeroMoserPair (f : Fin p → ℂ[X]) (M L : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    Prop where
  comm : L * M - M * L = 1 - onesMatrix
  nil : IsNilpotent L
  eq : ∀ (b : ℂ) (U : Matrix (Fin n) (Fin n) ℂ), (1 - b • L) * U = 1 →
    Wr (oneSubDeriv b f) = C c * detXAdd (M - b • U)

lemma inv_smul_comm (L V : Matrix (Fin n) (Fin n) ℂ) (a : ℂ)
    (hV : (1 - a • L) * V = 1) : L * V = V * L := by
  have hV' : V * (1 - a • L) = 1 := mul_eq_one_comm.mp hV
  have h1 : V * ((1 - a • L) * L) * V = V * (L * (1 - a • L)) * V := by
    congr 2
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  rw [← mul_assoc V, hV', one_mul, mul_assoc V, mul_assoc L, hV, mul_one] at h1
  exact h1

/-- The sum of the powers `(b • L) ^ k` for `k < N`. -/
@[expose] public def truncGeom (N : ℕ) (L : Matrix (Fin n) (Fin n) ℂ) (b : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ k ∈ Finset.range N, (b • L) ^ k

/-- If `L ^ N = 0`, `truncGeom N L b` is a right inverse of `1 - b • L`: a corollary of
`mul_neg_geom_sum`. -/
public lemma truncGeom_mul {N : ℕ} {L : Matrix (Fin n) (Fin n) ℂ} (hL : L ^ N = 0) (b : ℂ) :
    (1 - b • L) * truncGeom N L b = 1 := by
  rw [truncGeom, mul_neg_geom_sum, _root_.smul_pow, hL, smul_zero, sub_zero]

lemma eq_truncGeom {N : ℕ} {L U : Matrix (Fin n) (Fin n) ℂ} (hL : L ^ N = 0) {b : ℂ}
    (hU : (1 - b • L) * U = 1) : U = truncGeom N L b := by
  have h1 : truncGeom N L b * (1 - b • L) = 1 := mul_eq_one_comm.mp (truncGeom_mul hL b)
  rw [← one_mul U, ← h1, mul_assoc, hU, mul_one]

lemma continuous_truncGeom (N : ℕ) (L : Matrix (Fin n) (Fin n) ℂ) : Continuous (truncGeom N L) := by
  unfold truncGeom
  exact continuous_finsetSum _ fun k _ => by
    simp only [_root_.smul_pow]
    fun_prop

/-- If `f` corresponds to `(M, L)` with factor `c`, its Wronskian is `c * det (X + M)`. -/
public lemma CalogeroMoserPair.wronskian_eq {f : Fin p → ℂ[X]} {M L : Matrix (Fin n) (Fin n) ℂ}
    {c : ℂ} (h : CalogeroMoserPair f M L c) : Wr f = C c * detXAdd M := by
  have h1 := h.eq 0 1 (by simp)
  have h2 : oneSubDeriv 0 f = f := by ext1 a; simp [oneSubDeriv]
  rw [h2] at h1
  simpa using h1

/-- The passage from `f` to `f - b₁ f'` of the module docstring, for `p > 0` and `c ≠ 0`. -/
public lemma CalogeroMoserPair.step (hp : 0 < p) {f : Fin p → ℂ[X]}
    {M L U₁ : Matrix (Fin n) (Fin n) ℂ} {c b₁ : ℂ} (hc : c ≠ 0) (h : CalogeroMoserPair f M L c)
    (h₁ : (1 - b₁ • L) * U₁ = 1) : CalogeroMoserPair (oneSubDeriv b₁ f) (M - b₁ • U₁) L c := by
  have h₁' : U₁ * (1 - b₁ • L) = 1 := mul_eq_one_comm.mp h₁
  have hf : Wr f ≠ 0 := by
    rw [h.wronskian_eq]; exact mul_ne_zero (by simpa using hc) (detXAdd_ne_zero M)
  refine ⟨?_, h.nil, ?_⟩
  · rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, inv_smul_comm L U₁ b₁ h₁, ← h.comm]
    abel
  obtain ⟨N, hN⟩ := h.nil
  -- distinct parameters
  have hne : ∀ (b₂ : ℂ) (U₂ : Matrix (Fin n) (Fin n) ℂ), b₂ ≠ b₁ → (1 - b₂ • L) * U₂ = 1 →
      Wr (oneSubDeriv b₂ (oneSubDeriv b₁ f)) = C c * detXAdd (M - b₁ • U₁ - b₂ • U₂) := by
    intro b₂ U₂ hb h₂
    have h₂' : U₂ * (1 - b₂ • L) = 1 := mul_eq_one_comm.mp h₂
    have e1 := wronskian_jacobi hp f hf b₁ b₂
    have e2 := detXAdd_jacobi M L U₁ U₂ b₁ b₂ h.comm h₁ h₁' h₂ h₂'
    rw [h.eq b₁ U₁ h₁, h.eq b₂ U₂ h₂, h.wronskian_eq, derivative_C_mul, derivative_C_mul] at e1
    rw [oneSubDeriv_comm]
    have h3 : C (b₁ - b₂) * (C c * detXAdd M) ≠ 0 :=
      mul_ne_zero (by simpa [sub_eq_zero] using hb.symm)
        (mul_ne_zero (by simpa using hc) (detXAdd_ne_zero M))
    apply mul_left_cancel₀ h3
    linear_combination e1 - C c ^ 2 * e2
  intro b₂ U₂ h₂
  rw [eq_truncGeom hN h₂]
  apply Polynomial.funext
  intro u
  have hcont1 : Continuous fun b : ℂ => (Wr (oneSubDeriv b (oneSubDeriv b₁ f))).eval u := by
    simp only [wronskian_eval, jets_oneSubDeriv]
    unfold jetDet jetShift
    refine Continuous.matrix_det ?_
    refine continuous_matrix fun a c => ?_
    simp only [of_apply]
    fun_prop
  have hcont2 : Continuous fun b : ℂ =>
      (C c * detXAdd (M - b₁ • U₁ - b • truncGeom N L b)).eval u := by
    simp only [eval_mul, eval_C, detXAdd_eval]
    refine continuous_const.mul (Continuous.matrix_det ?_)
    have := continuous_truncGeom N L
    fun_prop
  have := Continuous.ext_on (dense_compl_singleton b₁) hcont1 hcont2 (fun b hb => by
    simp only [hne b (truncGeom N L b) hb (truncGeom_mul hN b)])
  exact congrFun this b₂

/-! ### Change of basis and echelon form -/

/-- The linear change `∑ d, P a d * f d` of the tuple `f`. -/
@[expose] public def basisChange (P : Matrix (Fin p) (Fin p) ℂ) (f : Fin p → ℂ[X]) : Fin p → ℂ[X] :=
  fun a => ∑ d, C (P a d) * f d

/-- A linear change of the tuple with matrix `P` multiplies the Wronskian by `det P`. -/
public lemma wronskian_basisChange (P : Matrix (Fin p) (Fin p) ℂ) (f : Fin p → ℂ[X]) :
    Wr (basisChange P f) = C P.det * Wr f := by
  have h : (Matrix.of fun a c : Fin p => derivative^[(c : ℕ)] (basisChange P f a)) =
      P.map C * Matrix.of fun a c : Fin p => derivative^[(c : ℕ)] (f a) := by
    ext1 a c
    simp only [of_apply, basisChange, Matrix.mul_apply, Matrix.map_apply]
    rw [iterate_derivative_sum]
    exact Finset.sum_congr rfl fun d _ => iterate_derivative_C_mul _ _ _
  rw [wronskian_eq_det, h, Matrix.det_mul, wronskian_eq_det]
  congr 1
  exact (RingHom.map_det C P).symm

lemma oneSubDeriv_basisChange (b : ℂ) (P : Matrix (Fin p) (Fin p) ℂ) (f : Fin p → ℂ[X]) :
    oneSubDeriv b (basisChange P f) = basisChange P (oneSubDeriv b f) := by
  ext1 a
  simp only [oneSubDeriv, basisChange, derivative_sum, derivative_C_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- The change with matrix `Q` followed by the one with matrix `P` has matrix `P * Q`. -/
public lemma basisChange_basisChange (P Q : Matrix (Fin p) (Fin p) ℂ) (f : Fin p → ℂ[X]) :
    basisChange P (basisChange Q f) = basisChange (P * Q) f := by
  ext1 a
  simp only [basisChange, Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring

lemma basisChange_one (f : Fin p → ℂ[X]) : basisChange 1 f = f := by
  ext1 a; simp [basisChange, Matrix.one_apply]

/-- If the Wronskian is nonzero, every polynomial of the tuple is nonzero: a corollary of
`Polynomial.linearIndependent_of_polynomialWronskian_ne_zero`. -/
public lemma ne_zero_of_wronskian_ne_zero {f : Fin p → ℂ[X]} (hf : Wr f ≠ 0) (a : Fin p) :
    f a ≠ 0 :=
  (linearIndependent_of_polynomialWronskian_ne_zero f hf).ne_zero a

lemma linearIndependent_basisChange {Q : Matrix (Fin p) (Fin p) ℂ} (hQ : Q.det ≠ 0)
    {f : Fin p → ℂ[X]} (hf : LinearIndependent ℂ f) : LinearIndependent ℂ (basisChange Q f) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  have h1 : c ᵥ* Q = 0 := by
    ext1 d
    refine hf (c ᵥ* Q) ?_ d
    rw [← hc]
    simp only [basisChange, vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by
      rw [← smul_eq_C_mul, smul_smul]
  exact fun a => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hQ h1) a

/-- A change of determinant `1` gives linearly independent polynomials pairwise distinct degrees. -/
public lemma exists_basisChange_natDegree_injective (f : Fin p → ℂ[X])
    (hf : LinearIndependent ℂ f) :
    ∃ P : Matrix (Fin p) (Fin p) ℂ, P.det = 1 ∧
      Function.Injective fun a => (basisChange P f a).natDegree := by
  induction hs : ∑ a, (f a).natDegree using Nat.strong_induction_on generalizing f with
  | _ s ih =>
  by_cases hinj : Function.Injective fun a => (f a).natDegree
  · exact ⟨1, Matrix.det_one, by rwa [basisChange_one]⟩
  · rw [Function.not_injective_iff] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have ha := hf.ne_zero a
    have hb := hf.ne_zero b
    set r : ℂ := -((f a).leadingCoeff / (f b).leadingCoeff) with hr
    set Q : Matrix (Fin p) (Fin p) ℂ := Matrix.transvection a b r with hQ
    have hQdet : Q.det = 1 := Matrix.det_transvection_of_ne a b hne r
    have hQf : ∀ d, basisChange Q f d = if d = a then f a + C r * f b else f d := by
      intro d
      simp only [basisChange, hQ, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, map_add, add_mul, Finset.sum_add_distrib]
      have e1 : ∑ x, C (if d = x then (1 : ℂ) else 0) * f x = f d := by
        rw [Finset.sum_eq_single d]
        · simp
        · intro x _ hx; rw [ite_eq_right hx.symm, map_zero, zero_mul]
        · simp
      have e2 : ∑ x, C (if a = d ∧ b = x then r else 0) * f x = if d = a then C r * f b else 0 := by
        rw [Finset.sum_eq_single b]
        · rcases eq_or_ne d a with h1 | h1
          · rw [ite_eq_left ⟨h1.symm, rfl⟩, ite_eq_left h1]
          · rw [ite_eq_right (fun h => h1 h.1.symm), ite_eq_right h1, map_zero, zero_mul]
        · intro x _ hx; rw [ite_eq_right (fun h => hx h.2.symm), map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [e1, e2]
      split_ifs with h
      · rw [h]
      · simp
    have hwr : LinearIndependent ℂ (basisChange Q f) :=
      linearIndependent_basisChange (by rw [hQdet]; exact one_ne_zero) hf
    have hlt : (basisChange Q f a).natDegree < (f a).natDegree := by
      have hla : (f a).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
      have hlb : (f b).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
      apply natDegree_lt_natDegree (hwr.ne_zero a)
      have hq : basisChange Q f a = f a - C ((f a).leadingCoeff / (f b).leadingCoeff) * f b := by
        rw [hQf, ite_eq_left rfl, hr, map_neg]; ring
      rw [hq]
      have hdc : (C ((f a).leadingCoeff / (f b).leadingCoeff) * f b).degree = (f b).degree :=
        degree_C_mul (div_ne_zero hla hlb)
      apply degree_sub_lt_left _ ha
      · rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlb]
      · rw [hdc, degree_eq_natDegree ha, degree_eq_natDegree hb]
        exact congrArg _ hab
    obtain ⟨P, hP, hPi⟩ := ih (∑ d, (basisChange Q f d).natDegree) (by
      rw [← hs]
      apply Finset.sum_lt_sum
      · intro d _
        rcases eq_or_ne d a with rfl | hd
        · exact hlt.le
        · rw [hQf, ite_eq_right hd]
      · exact ⟨a, Finset.mem_univ _, hlt⟩) (basisChange Q f) hwr rfl
    exact ⟨P * Q, by rw [Matrix.det_mul, hP, hQdet, one_mul], by rwa [← basisChange_basisChange]⟩

lemma prod_coeff_top {ι : Type*} (s : Finset ι) (h : ι → ℂ[X]) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (h i).natDegree ≤ d i) :
    (∏ i ∈ s, h i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, h i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (h i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hd j (Finset.mem_insert_of_mem hj)
    have h3 := hd i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    refine ⟨natDegree_mul_le.trans (add_le_add h3 h1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le h3 h1, h2]

/-- The degree bound and the coefficient of the module docstring, if `deg (g a) ≤ e a`. -/
public lemma wronskian_coeff_top (g : Fin p → ℂ[X]) (e : Fin p → ℕ)
    (he : ∀ a, (g a).natDegree ≤ e a) (N : ℕ) (hN : N + ∑ c : Fin p, (c : ℕ) = ∑ a, e a) :
    (Wr g).natDegree ≤ N ∧ (Wr g).coeff N = (∏ a, (g a).coeff (e a)) *
      (Matrix.of fun a c : Fin p => ((e a).descFactorial c : ℂ)).det := by
  have key : ∀ σ : Equiv.Perm (Fin p),
      (∏ i : Fin p, derivative^[(i : ℕ)] (g (σ i))).natDegree ≤ N ∧
      (∏ i : Fin p, derivative^[(i : ℕ)] (g (σ i))).coeff N =
        ∏ i : Fin p, ((e (σ i)).descFactorial i : ℂ) * (g (σ i)).coeff (e (σ i)) := by
    intro σ
    by_cases hσ : ∀ i : Fin p, (i : ℕ) ≤ e (σ i)
    · have hsum : ∑ i : Fin p, (e (σ i) - (i : ℕ)) = N := by
        have h1 : ∑ i : Fin p, (e (σ i) - (i : ℕ)) + ∑ c : Fin p, (c : ℕ) = ∑ a, e a := by
          rw [← Finset.sum_add_distrib, ← Equiv.sum_comp σ e]
          exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hσ i)
        omega
      obtain ⟨h1, h2⟩ := prod_coeff_top Finset.univ (fun i : Fin p =>
          derivative^[(i : ℕ)] (g (σ i)))
        (fun i : Fin p => e (σ i) - (i : ℕ)) (fun i _ => (natDegree_iterate_derivative _ _).trans
          (Nat.sub_le_sub_right (he _) _))
      rw [hsum] at h1 h2
      refine ⟨h1, h2.trans (Finset.prod_congr rfl fun i _ => ?_)⟩
      rw [coeff_iterate_derivative, Nat.sub_add_cancel (hσ i), nsmul_eq_mul]
    · push Not at hσ
      obtain ⟨i, hi⟩ := hσ
      have h0 : derivative^[(i : ℕ)] (g (σ i)) = 0 :=
        iterate_derivative_eq_zero ((he _).trans_lt hi)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [Nat.descFactorial_of_lt hi]; simp)]
      simp
  constructor
  · rw [wronskian_eq_det, Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (natDegree_smul_le _ _).trans ?_
    exact (key σ).1
  · rw [wronskian_eq_det, Matrix.det_apply', Matrix.det_apply', finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : (((Equiv.Perm.sign σ : ℤ) : ℂ[X]) *
        ∏ i, (Matrix.of fun a c : Fin p => derivative^[(c : ℕ)] (g a)) (σ i) i).coeff N =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin p, derivative^[(i : ℕ)] (g (σ i))).coeff N := by
      rw [← C_eq_intCast, coeff_C_mul]; rfl
    rw [h1, (key σ).2, Finset.prod_mul_distrib, Equiv.prod_comp σ fun a => (g a).coeff (e a)]
    simp only [of_apply]; ring

/-- The determinant of the falling factorials of the `e a` is the Vandermonde determinant of `e`:
a corollary, for the polynomials `descPochhammer ℂ c`, of
`Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`. -/
public lemma det_descFactorial (e : Fin p → ℕ) :
    (Matrix.of fun a c : Fin p => ((e a).descFactorial c : ℂ)).det =
      (vandermonde fun a => (e a : ℂ)).det := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun i => descPochhammer ℂ i)
    (fun i => descPochhammer_natDegree ℂ i) (fun i => monic_descPochhammer ℂ i)]
  congr 1
  ext a c
  rw [of_apply, of_apply, descPochhammer_eval_eq_descFactorial ℂ]

lemma sum_range_card_le (s : Finset ℕ) : ∑ i ∈ Finset.range s.card, i ≤ ∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.sum_range_succ, add_comm]
    have : s.card ≤ a := by
      calc s.card ≤ (Finset.range a).card :=
            Finset.card_le_card fun x hx => Finset.mem_range.mpr (hs x hx)
        _ = a := Finset.card_range a
    omega

/-- The sum of `p` distinct natural numbers is at least `0 + 1 + ⋯ + (p - 1)`. -/
public lemma exists_add_sum_eq_sum (e : Fin p → ℕ) (he : Function.Injective e) :
    ∃ N, N + ∑ c : Fin p, (c : ℕ) = ∑ a, e a := by
  have h := sum_range_card_le (Finset.univ.image e)
  rw [Finset.card_image_of_injective _ he, Finset.sum_image fun a _ b _ h => he h,
    Finset.card_univ, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range (fun i => i)] at h
  exact ⟨_, Nat.sub_add_cancel h⟩

/-- The Vandermonde determinant of distinct natural numbers is nonzero: a corollary of
`Matrix.det_vandermonde_ne_zero_iff`. -/
public lemma vandermonde_natCast_ne_zero {e : Fin p → ℕ} (he : Function.Injective e) :
    (vandermonde fun a => (e a : ℂ)).det ≠ 0 := by
  rw [Matrix.det_vandermonde_ne_zero_iff]
  exact fun a b h => he (Nat.cast_injective (R := ℂ) h)

/-- Linearly independent polynomials have a nonzero Wronskian. -/
public lemma wronskian_ne_zero (f : Fin p → ℂ[X]) (hf : LinearIndependent ℂ f) : Wr f ≠ 0 := by
  obtain ⟨P, hP, hinj⟩ := exists_basisChange_natDegree_injective f hf
  set g := basisChange P f with hg
  have hwg : Wr g = Wr f := by rw [hg, wronskian_basisChange, hP]; simp
  obtain ⟨N, hN⟩ := exists_add_sum_eq_sum _ hinj
  obtain ⟨-, h2⟩ := wronskian_coeff_top g _ (fun a => le_rfl) N hN
  have hg0 : ∀ a, g a ≠ 0 :=
    (linearIndependent_basisChange (by rw [hP]; exact one_ne_zero) hf).ne_zero
  rw [← hwg]
  intro h0
  rw [h0, coeff_zero, det_descFactorial] at h2
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => leadingCoeff_ne_zero.mpr (hg0 a))
    (vandermonde_natCast_ne_zero hinj) h2.symm

/-- If `Wr f ≠ 0`, the Wronskian of `f - b f'` has the degree and leading coefficient of `Wr f`. -/
public lemma wronskian_oneSubDeriv_top (f : Fin p → ℂ[X]) (hf : Wr f ≠ 0) (b : ℂ) :
    (Wr (oneSubDeriv b f)).natDegree ≤ (Wr f).natDegree ∧
      (Wr (oneSubDeriv b f)).coeff (Wr f).natDegree = (Wr f).leadingCoeff := by
  obtain ⟨P, hP, hinj⟩ := exists_basisChange_natDegree_injective f
      (linearIndependent_of_polynomialWronskian_ne_zero f hf)
  set g := basisChange P f with hg
  set e : Fin p → ℕ := fun a => (g a).natDegree with he
  have hwg : Wr g = Wr f := by rw [hg, wronskian_basisChange, hP]; simp
  have hwd : Wr (oneSubDeriv b g) = Wr (oneSubDeriv b f) := by
      rw [hg, oneSubDeriv_basisChange, wronskian_basisChange, hP]; simp
  obtain ⟨N, hN⟩ := exists_add_sum_eq_sum e hinj
  obtain ⟨h1, h2⟩ := wronskian_coeff_top g e (fun a => le_rfl) N hN
  have hg0 : ∀ a, g a ≠ 0 := ne_zero_of_wronskian_ne_zero (by rw [hwg]; exact hf)
  have hne : (Wr g).coeff N ≠ 0 := by
    rw [h2, det_descFactorial]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => leadingCoeff_ne_zero.mpr (hg0 a))
      (vandermonde_natCast_ne_zero hinj)
  have hdeg : (Wr g).natDegree = N := le_antisymm h1 (le_natDegree_of_ne_zero hne)
  have hd1 : ∀ a, (oneSubDeriv b g a).natDegree ≤ e a := fun a =>
    (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans
      ((natDegree_derivative_le _).trans (Nat.sub_le _ _))))
  have hd2 : ∀ a, (oneSubDeriv b g a).coeff (e a) = (g a).coeff (e a) := by
    intro a
    rw [oneSubDeriv, coeff_sub, coeff_C_mul, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
    simp
  obtain ⟨h3, h4⟩ := wronskian_coeff_top (oneSubDeriv b g) e hd1 N hN
  rw [← hwd, ← hwg, hdeg]
  refine ⟨h3, ?_⟩
  rw [h4, leadingCoeff, hdeg, h2]
  simp only [hd2]

end SecantConjecture

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import MathlibExt.AlgebraicGeometry.SecantConjecture.JointEigenvector
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.AlgebraicGeometry.SecantConjecture.SimpleRoots

/-!
# The eigenvector equation at a set of points

For `y : Fin p → ℂ`, `borelEval y` is the linear form on the polynomials in `p` variables which
sends the monomial `∏ b, X b ^ e b` to `∏ b, y b ^ e b / (e b)!`. For a tuple `f` of `q + p`
polynomials, `evalDet f y` is the determinant whose rows consist of the values at `0` of the first
`q` derivatives of `f i` and of the values at the points `y j` of the `q`-th derivative of `f i`.

If `φ` is a joint eigenvector of `f`, with `c` the leading coefficient of the Wronskian of `f`,
then `c * ∑ σ, borelWeight z y σ * φ (σ * w) = evalDet f y * φ w` (`borelWeight_eigen`), where
`borelWeight z y σ` is the value of `borelEval y` at the product of the Vandermonde polynomial in
the variables with the weight polynomial of `σ`.
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-- The polynomial with coefficients `k! c k`, where `c k` are the coefficients of `h`. -/
def factorialMul (h : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (h.natDegree + 1), C ((k.factorial : ℂ) * h.coeff k) * X ^ k

lemma factorialMul_coeff (h : ℂ[X]) (k : ℕ) :
    (factorialMul h).coeff k = (k.factorial : ℂ) * h.coeff k := by
  rw [factorialMul, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hk), mul_zero]

/-- The linear form on polynomials which sends `X ^ k` to `t ^ k / k!`. -/
def borelEval₁ (t : ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun P := P.sum fun k c => c * (t ^ k / (k.factorial : ℂ))
  map_add' P Q := by
    rw [Polynomial.sum_add_index] <;> intros <;> ring
  map_smul' c P := by
    rw [Polynomial.sum_smul_index _ _ _ (by intros; ring), RingHom.id_apply, smul_eq_mul,
      Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma borelEval₁_apply (t : ℂ) (P : ℂ[X]) {N : ℕ} (hN : P.natDegree < N) :
    borelEval₁ t P = ∑ k ∈ Finset.range N, P.coeff k * (t ^ k / (k.factorial : ℂ)) :=
  Polynomial.sum_over_range' P (f := fun k c => c * (t ^ k / (k.factorial : ℂ)))
    (fun _ => by ring) N hN

lemma borelEval₁_factorialMul (t : ℂ) (h : ℂ[X]) : borelEval₁ t (factorialMul h) = h.eval t := by
  have h1 : (factorialMul h).natDegree < h.natDegree + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [factorialMul_coeff, coeff_eq_zero_of_natDegree_lt hm, mul_zero]
  rw [borelEval₁_apply t _ h1, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [factorialMul_coeff]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- Up to the factors `k!`, the value at `a` of `g - a g'` is the value at `0` of `g`. -/
lemma factorialMul_oneSub_eval (a : ℂ) (g : ℂ[X]) :
    (factorialMul (g - C a * derivative g)).eval a = g.eval 0 := by
  set h := g - C a * derivative g with hh
  have hdeg : (factorialMul h).natDegree < g.natDegree + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [factorialMul_coeff, hh, coeff_sub, coeff_C_mul, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt hm,
      coeff_eq_zero_of_natDegree_lt (hm.trans (Nat.lt_succ_self m))]
    simp
  rw [eval_eq_sum_range' hdeg]
  have h1 : ∀ k, (factorialMul h).coeff k * a ^ k =
      (fun k => (k.factorial : ℂ) * g.coeff k * a ^ k) k -
        (fun k => (k.factorial : ℂ) * g.coeff k * a ^ k) (k + 1) := by
    intro k
    simp only [factorialMul_coeff, hh, coeff_sub, coeff_C_mul, coeff_derivative, Nat.factorial_succ]
    push_cast; ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_range_sub']
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self g.natDegree), ← coeff_zero_eq_eval_zero]
  simp

/-- The linear form which sends `∏ b, X b ^ e b` to `∏ b, y b ^ e b / (e b)!`. -/
@[expose] public def borelEval (y : Fin p → ℂ) : MvPolynomial (Fin p) ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials (Fin p) ℂ).constr ℂ
    fun m => ∏ b, (y b ^ m b / ((m b).factorial : ℂ))

/-- The value of `borelEval y` at the monomial `c ∏ b, X b ^ m b`. -/
public lemma borelEval_monomial (y : Fin p → ℂ) (m : Fin p →₀ ℕ) (c : ℂ) :
    borelEval y (MvPolynomial.monomial m c) = c * ∏ b, (y b ^ m b / ((m b).factorial : ℂ)) := by
  have h1 : MvPolynomial.monomial m c = c • (MvPolynomial.basisMonomials (Fin p) ℂ m) := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, borelEval, Module.Basis.constr_basis, smul_eq_mul]

lemma borelEval_prod (y : Fin p → ℂ) (P : Fin p → ℂ[X]) (c : ℂ) :
    borelEval y (MvPolynomial.C c * ∏ b, aeval (MvPolynomial.X b : MvPolynomial (Fin p) ℂ) (P b)) =
      c * ∏ b, borelEval₁ (y b) (P b) := by
  set N := ∑ b, (P b).natDegree + 1 with hN
  have hb : ∀ b, (P b).natDegree < N := by
    intro b
    have := Finset.single_le_sum (f := fun b => (P b).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)
    omega
  have h1 : ∀ b, aeval (MvPolynomial.X b : MvPolynomial (Fin p) ℂ) (P b) =
      ∑ k ∈ Finset.range N, MvPolynomial.C ((P b).coeff k) * MvPolynomial.X b ^ k := by
    intro b
    rw [aeval_eq_sum_range' (hb b)]
    exact Finset.sum_congr rfl fun k _ => MvPolynomial.smul_eq_C_mul _ _
  simp only [h1, borelEval₁_apply _ _ (hb _)]
  rw [Finset.prod_univ_sum, Finset.prod_univ_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have h2 : (∏ b, (MvPolynomial.C ((P b).coeff (κ b)) * MvPolynomial.X b ^ κ b) :
      MvPolynomial (Fin p) ℂ) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm κ) (∏ b, (P b).coeff (κ b)) := by
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [h2, MvPolynomial.C_mul_monomial, borelEval_monomial, mul_assoc, ← Finset.prod_mul_distrib]
  rfl

/-! ### The evaluation matrix -/

variable {q : ℕ}

/-- The matrix with rows the values at `0` of the first `q` derivatives of `f i`, followed by the
polynomials `factorialMul` of the `q`-th derivative of `f i` in the `p` variables. -/
def evalMatrixPoly (f : Fin (q + p) → ℂ[X]) :
    Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) (MvPolynomial (Fin p) ℂ) :=
  Matrix.of fun i c => Sum.elim
    (fun c : Fin q => MvPolynomial.C ((derivative^[(c : ℕ)] (f (finSumFinEquiv i))).eval 0))
    (fun j : Fin p => aeval (MvPolynomial.X j : MvPolynomial (Fin p) ℂ)
      (factorialMul (derivative^[q] (f (finSumFinEquiv i))))) c

/-- The determinant of the derivatives of the `f i` of order `< q` at `0` and `q` at the `y j`. -/
@[expose] public def evalDet (f : Fin (q + p) → ℂ[X]) (y : Fin p → ℂ) : ℂ :=
  (Matrix.of fun (i c : Fin q ⊕ Fin p) => Sum.elim
    (fun c : Fin q => (derivative^[(c : ℕ)] (f (finSumFinEquiv i))).eval 0)
    (fun j : Fin p => (derivative^[q] (f (finSumFinEquiv i))).eval (y j)) c).det

lemma borelEval_det (f : Fin (q + p) → ℂ[X]) (y : Fin p → ℂ) :
    borelEval y (evalMatrixPoly f).det = evalDet f y := by
  rw [Matrix.det_apply', evalDet, Matrix.det_apply', map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [evalMatrixPoly, of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← map_prod]
  have : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin p) ℂ)) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
  rw [this, ← mul_assoc, ← map_mul, borelEval_prod]
  simp only [borelEval₁_factorialMul]
  ring

lemma derivAct_eval_zero (r g : ℂ[X]) {N : ℕ} (hr : r.natDegree < N) :
    (derivAct r g).eval 0 = ∑ c : Fin N, r.coeff c * (derivative^[(c : ℕ)] g).eval 0 := by
  rw [derivAct_eq_sum, eval_finsetSum]
  simp only [eval_mul, eval_C]
  rw [Fin.sum_univ_eq_sum_range (fun c => r.coeff c * (derivative^[c] g).eval 0) N]
  apply Finset.sum_subset (fun k hk => by rw [Finset.mem_range] at *; omega)
  intro k _ hk
  rw [coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hk; omega), zero_mul]

lemma natDegree_oneSubProd_le (s : List ℂ) : (oneSubProd s).natDegree ≤ s.length := by
  induction s with
  | nil => simp [oneSubProd]
  | cons b s ih =>
    rw [oneSubProd_cons, List.length_cons]
    refine natDegree_mul_le.trans ?_
    have : (1 - C b * X : ℂ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_one]
      exact max_le (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    omega

/-- The coefficients of the polynomials `X ^ c ∏ l, (1 - a l X)`, for `c < q`, and
`X ^ q ∏ l ≠ j, (1 - a l X)`. -/
def transitionMatrix (q : ℕ) (a : Fin p → ℂ) : Matrix (Fin (q + p)) (Fin q ⊕ Fin p) ℂ :=
  Matrix.of fun c' c => Sum.elim
    (fun c : Fin q => (X ^ (c : ℕ) * oneSubProd (List.ofFn a)).coeff c')
    (fun j : Fin p => (X ^ q * oneSubProd ((List.ofFn a).erase (a j))).coeff c') c

lemma evalMatrixPoly_map_eval (f g : Fin (q + p) → ℂ[X]) (a : Fin p → ℂ)
    (hg : ∀ i, derivAct (oneSubProd (List.ofFn a)) (g i) = f i) :
    (evalMatrixPoly f).map (MvPolynomial.eval a) =
      ((Matrix.of fun i c : Fin (q + p) => (derivative^[(c : ℕ)] (g i)).eval 0) *
        transitionMatrix q a).submatrix
        finSumFinEquiv id := by
  ext i c
  have hlen : (List.ofFn a).length = p := List.length_ofFn
  rcases c with c | j
  · simp only [evalMatrixPoly, Matrix.map_apply, of_apply, Sum.elim_inl, MvPolynomial.eval_C,
      Matrix.submatrix_apply, id, Matrix.mul_apply, transitionMatrix]
    rw [← hg, ← derivAct_X_pow, ← derivAct_mul, derivAct_eval_zero (N := q + p)]
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · refine natDegree_mul_le.trans_lt ?_
      have h1 := natDegree_oneSubProd_le (List.ofFn a)
      have h2 := natDegree_X_pow_le (R := ℂ) (c : ℕ)
      have := c.isLt
      omega
  · simp only [evalMatrixPoly, Matrix.map_apply, of_apply, Sum.elim_inr, Matrix.submatrix_apply, id,
      Matrix.mul_apply, transitionMatrix]
    have hmem : a j ∈ List.ofFn a := (List.mem_ofFn' _ _).mpr ⟨j, rfl⟩
    have hperm : oneSubProd (List.ofFn a) = (1 - C (a j) * X) *
        oneSubProd ((List.ofFn a).erase (a j)) := by
      rw [← oneSubProd_cons]
      exact ((List.perm_cons_erase hmem).map _).prod_eq
    have h1 : derivative^[q] (f (finSumFinEquiv i)) =
        derivAct (X ^ q * oneSubProd ((List.ofFn a).erase (a j))) (g (finSumFinEquiv i)) -
          C (a j) * derivative (derivAct (X ^ q * oneSubProd ((List.ofFn a).erase (a j)))
            (g (finSumFinEquiv i))) := by
      rw [← derivAct_one_sub, ← derivAct_mul, ← hg, ← derivAct_X_pow, ← derivAct_mul]
      congr 1
      rw [hperm]; ring
    have h2 : MvPolynomial.eval a (aeval (MvPolynomial.X j : MvPolynomial (Fin p) ℂ)
        (factorialMul (derivative^[q] (f (finSumFinEquiv i))))) =
        (factorialMul (derivative^[q] (f (finSumFinEquiv i)))).eval (a j) := by
      generalize factorialMul (derivative^[q] (f (finSumFinEquiv i))) = P
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => rw [map_add, map_add, hP, hQ, eval_add]
      | monomial k c => simp [aeval_monomial]
    rw [h2, h1, factorialMul_oneSub_eval, derivAct_eval_zero (N := q + p)]
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · refine natDegree_mul_le.trans_lt ?_
      have h1 := natDegree_oneSubProd_le ((List.ofFn a).erase (a j))
      have h2 := natDegree_X_pow_le (R := ℂ) q
      rw [List.length_erase_of_mem hmem, hlen] at h1
      have := j.isLt
      omega

lemma exists_derivAct_eq {P : ℕ} (a : Fin p → ℂ) (f : Fin P → ℂ[X]) :
    ∃ g : Fin P → ℂ[X], (∀ i, derivAct (oneSubProd (List.ofFn a)) (g i) = f i) ∧
      ∀ i, ∃ r : ℂ[X], r.coeff 0 = 1 ∧ g i = derivAct r (f i) := by
  obtain ⟨t, v, htv⟩ := exists_oneSubProd_inverse (List.ofFn a) (∑ i, (f i).natDegree)
  refine ⟨fun i => derivAct (oneSubProd t) (f i), fun i => ?_, fun i => ⟨oneSubProd t, ?_, rfl⟩⟩
  · rw [← derivAct_mul, mul_comm, derivAct_oneSubProd_inverse a htv]
    exact Finset.single_le_sum (f := fun i => (f i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  · rw [coeff_zero_eq_eval_zero, oneSubProd_eval_zero]

/-- The `c`-th derivative of `X ^ e` at `0` is `e!` if `c = e` and `0` otherwise. -/
public lemma iterate_derivative_X_pow_eval_zero (e c : ℕ) :
    (derivative^[c] (X ^ e : ℂ[X])).eval 0 = if c = e then (e.factorial : ℂ) else 0 := by
  have := jets_sub_pow 0 e c
  simpa using this

lemma det_jets_eq_wronskian_eval (g : Fin p → ℂ[X]) :
    (Matrix.of fun i c : Fin p => (derivative^[(c : ℕ)] (g i)).eval 0).det = (Wr g).eval 0 := by
  rw [wronskian_eval]; rfl

lemma eval_aeval_X (a : Fin p → ℂ) (j : Fin p) (P : ℂ[X]) :
    MvPolynomial.eval a (aeval (MvPolynomial.X j : MvPolynomial (Fin p) ℂ) P) = P.eval (a j) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, eval_add]
  | monomial k c => simp [aeval_monomial]

lemma factorialMul_monomial (q e : ℕ) :
    factorialMul (derivative^[q] (C ((e.factorial : ℂ))⁻¹ * X ^ e)) = if q ≤
      e then X ^ (e - q) else 0 := by
  have hfac : (e.factorial : ℂ) ≠ 0 := by exact_mod_cast e.factorial_ne_zero
  ext k
  rw [factorialMul_coeff, coeff_iterate_derivative, nsmul_eq_mul, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · subst h1
    rw [Nat.add_sub_cancel, coeff_X_pow_self]
    have h3 : (k.factorial : ℂ) * ((k + q).descFactorial q : ℂ) = ((k + q).factorial : ℂ) := by
      rw [← Nat.cast_mul]
      congr 1
      have := Nat.factorial_mul_descFactorial (Nat.le_add_left q k)
      rwa [Nat.add_sub_cancel] at this
    rw [← mul_assoc, h3, mul_inv_cancel₀ hfac]
  · omega
  · rw [coeff_X_pow, ite_eq_right (by omega)]; simp
  · simp

/-- The determinant of the transition matrix is the Vandermonde determinant of `a`. -/
lemma det_transitionMatrix (a : Fin p → ℂ) :
    ((transitionMatrix q a).submatrix finSumFinEquiv id).det = (vandermonde a).det := by
  set f : Fin (q + p) → ℂ[X] := fun i => C ((i : ℕ).factorial : ℂ)⁻¹ * X ^ (i : ℕ) with hf
  obtain ⟨g, hg, hg'⟩ := exists_derivAct_eq a f
  have h1 := evalMatrixPoly_map_eval f g a hg
  have hfac : ∀ i : ℕ, (i.factorial : ℂ) ≠ 0 := fun i => by exact_mod_cast i.factorial_ne_zero
  have hJ : (Matrix.of fun i c : Fin (q + p) => (derivative^[(c : ℕ)] (g i)).eval 0).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_eq_one
      intro i _
      obtain ⟨r, hr, hgr⟩ := hg' i
      rw [of_apply, hgr, ← derivAct_X_pow, ← derivAct_mul]
      rw [derivAct_eval_zero (N := (X ^ (i : ℕ) * r).natDegree + 1 + i) _ _ (by omega),
        Finset.sum_eq_single ⟨i, by omega⟩]
      · simp only [hf]
        rw [iterate_derivative_C_mul, eval_mul, eval_C, iterate_derivative_X_pow_eval_zero,
          ite_eq_left rfl, inv_mul_cancel₀ (hfac _), mul_one, coeff_X_pow_mul', ite_eq_left le_rfl,
          Nat.sub_self, hr]
      · intro b _ hb
        simp only [hf]
        rw [iterate_derivative_C_mul, eval_mul, iterate_derivative_X_pow_eval_zero,
          ite_eq_right (fun h => hb (Fin.ext h))]
        simp
      · simp
    · intro i c hic
      obtain ⟨r, hr, hgr⟩ := hg' i
      have hdeg : (g i).natDegree ≤ i := by
        rw [hgr]
        refine (natDegree_derivAct_le _ _).trans ?_
        exact natDegree_C_mul_X_pow_le _ _
      have hic' : (i : ℕ) < c := hic
      rw [of_apply, iterate_derivative_eq_zero (hdeg.trans_lt hic'), eval_zero]
  have h2 : (evalMatrixPoly f).map (MvPolynomial.eval a) =
      fromBlocks 1 0 0 (Matrix.of fun i j : Fin p => a j ^ (i : ℕ)) := by
    have e1 : ∀ (i : Fin (q + p)) (c : ℕ),
        (derivative^[c] (f i)).eval 0 = if c = i then 1 else 0 := by
      intro i c
      simp only [hf]
      rw [iterate_derivative_C_mul, eval_mul, eval_C, iterate_derivative_X_pow_eval_zero]
      split_ifs
      · exact inv_mul_cancel₀ (hfac _)
      · simp
    ext i c
    rcases i with i | i <;> rcases c with c | c
    · simp only [evalMatrixPoly, Matrix.map_apply, of_apply, Sum.elim_inl, MvPolynomial.eval_C, e1,
        fromBlocks_apply₁₁, Matrix.one_apply, finSumFinEquiv_apply_left, Fin.val_castAdd]
      simp [Fin.ext_iff, eq_comm]
    · simp only [evalMatrixPoly, Matrix.map_apply, of_apply, Sum.elim_inr, eval_aeval_X,
        fromBlocks_apply₁₂, Matrix.zero_apply, finSumFinEquiv_apply_left, hf, factorialMul_monomial,
        Fin.val_castAdd]
      have h0 : ¬ (q ≤ (i : ℕ)) := not_le.mpr i.isLt
      simp [h0]
    · simp only [evalMatrixPoly, Matrix.map_apply, of_apply, Sum.elim_inl, MvPolynomial.eval_C, e1,
        fromBlocks_apply₂₁, Matrix.zero_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
      have h0 : (c : ℕ) ≠ q + (i : ℕ) := by have := c.isLt; omega
      simp [h0]
    · simp only [evalMatrixPoly, Matrix.map_apply, of_apply, Sum.elim_inr, eval_aeval_X,
        fromBlocks_apply₂₂, finSumFinEquiv_apply_right, hf, factorialMul_monomial, Fin.val_natAdd]
      simp
  have h3 := congrArg Matrix.det h1
  rw [h2, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    ← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv _, Matrix.det_mul,
    Matrix.det_submatrix_equiv_self, hJ, one_mul] at h3
  rw [← h3, ← Matrix.det_transpose]
  rfl

/-- The value at `a` of the determinant of `evalMatrixPoly f`. -/
lemma eval_det_evalMatrixPoly (f g : Fin (q + p) → ℂ[X]) (a : Fin p → ℂ)
    (hg : ∀ i, derivAct (oneSubProd (List.ofFn a)) (g i) = f i) :
    MvPolynomial.eval a (evalMatrixPoly f).det = (Wr g).eval 0 * (vandermonde a).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, evalMatrixPoly_map_eval f g a hg,
    ← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv _, Matrix.det_mul,
    Matrix.det_submatrix_equiv_self, det_transitionMatrix, det_jets_eq_wronskian_eval]

/-- The polynomial whose value at `a` is `colouringWeight z a σ`. -/
@[expose] public def weightPoly (z : Fin n → ℂ) (p : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin p) ℂ :=
  ∑ g ∈ Finset.univ.filter (fun g : Fin n → Option (Fin p) =>
    (∀ l, g (σ l) = g l) ∧ ∀ l, g l = none → σ l = l),
      ∏ l, (g l).elim (MvPolynomial.C (z l)) MvPolynomial.X

/-- The value of `weightPoly z p σ` at `a` is `colouringWeight z a σ`. -/
public lemma weightPoly_eval (z : Fin n → ℂ) (a : Fin p → ℂ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval a (weightPoly z p σ) = colouringWeight z a σ := by
  rw [weightPoly, colouringWeight, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  cases g l <;> simp

/-- The Vandermonde determinant of the variables. -/
@[expose] public def vandermondePoly (p : ℕ) : MvPolynomial (Fin p) ℂ :=
  (vandermonde fun i : Fin p => MvPolynomial.X i).det

lemma vandermondePoly_eval (a : Fin p → ℂ) :
    MvPolynomial.eval a (vandermondePoly p) = (vandermonde a).det := by
  rw [vandermondePoly, RingHom.map_det]
  congr 1
  ext i j
  simp [vandermonde_apply]

/-- The value of `borelEval y` at `vandermondePoly p * weightPoly z p σ`. -/
@[expose] public def borelWeight (z : Fin n → ℂ) (y : Fin p → ℂ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  borelEval y (vandermondePoly p * weightPoly z p σ)

/-- The eigenvector equation with the weights `borelWeight z y`, for a joint eigenvector of `f`. -/
public theorem borelWeight_eigen (f : Fin (q + p) → ℂ[X]) {z : Fin n → ℂ}
    {φ : Equiv.Perm (Fin n) → ℂ} (h : IsJointEigenvector f n z φ) (y : Fin p → ℂ)
    (w : Equiv.Perm (Fin n)) :
    (Wr f).leadingCoeff * ∑ σ, borelWeight z y σ * φ (σ * w) = evalDet f y * φ w := by
  have key : MvPolynomial.C (Wr f).leadingCoeff * ∑ σ, (vandermondePoly p * weightPoly z p σ) *
      MvPolynomial.C (φ (σ * w)) = (evalMatrixPoly f).det * MvPolynomial.C (φ w) := by
    apply MvPolynomial.funext
    intro a
    obtain ⟨g, hg, -⟩ := exists_derivAct_eq a f
    have h1 := h p a g hg w
    rw [map_mul, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_C,
      eval_det_evalMatrixPoly f g a hg]
    simp only [map_mul, MvPolynomial.eval_C, weightPoly_eval, vandermondePoly_eval]
    have h2 : ∑ σ, (vandermonde a).det * colouringWeight z a σ * φ (σ * w) =
        (vandermonde a).det * ∑ σ, colouringWeight z a σ * φ (σ * w) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]
    linear_combination (vandermonde a).det * h1
  have h3 := congrArg (borelEval y) key
  rw [mul_comm (evalMatrixPoly f).det, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
    map_smul, map_smul, borelEval_det, map_sum, smul_eq_mul, smul_eq_mul, mul_comm (φ w)] at h3
  rw [← h3]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_comm (vandermondePoly p * weightPoly z p σ), ← MvPolynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul, borelWeight, mul_comm]

end SecantConjecture

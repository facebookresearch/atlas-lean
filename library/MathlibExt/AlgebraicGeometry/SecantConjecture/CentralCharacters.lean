/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SecantConjecture.EvaluationDeterminant
public import MathlibExt.AlgebraicGeometry.SecantConjecture.SymmetricGroupCenter
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import MathlibExt.AlgebraicGeometry.SecantConjecture.GeneralizedVandermonde

/-!
# Nonnegativity of central characters at class weights

For `y : Fin p → ℂ`, the function `classWeight n y` on the symmetric group of `Fin n`, which is
`borelWeight z y` for `z = 0`, is a class function. If `0 < y 0 < ⋯ < y (p - 1)` are real numbers,
every character of the centre of the group algebra takes a nonnegative real value at the central
element defined by `classWeight n y` (`character_classWeight_nonneg`).
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-! ### Class functions -/

lemma weightPoly_zero_conj (p : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    weightPoly (0 : Fin n → ℂ) p (τ * σ * τ⁻¹) = weightPoly 0 p σ := by
  unfold weightPoly
  refine Finset.sum_nbij' (fun g l => g (τ l)) (fun g l => g (τ⁻¹ l)) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => ?_, fun l hl => ?_⟩
    · have := h1 (τ l); simpa using this
    · have := h2 (τ l) hl; simpa using this
  · intro g hg
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => ?_, fun l hl => ?_⟩
    · have := h1 (τ⁻¹ l); simpa using this
    · have := h2 (τ⁻¹ l) hl
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, this]
      exact τ.apply_symm_apply l
  · intro g _; ext1 l; simp
  · intro g _; ext1 l; simp
  · intro g _
    exact (Equiv.prod_comp τ
      (fun l => (g l).elim (MvPolynomial.C ((0 : Fin n → ℂ) l)) MvPolynomial.X)).symm

lemma weightPoly_zero_inv (p : ℕ) (σ : Equiv.Perm (Fin n)) :
    weightPoly (0 : Fin n → ℂ) p σ⁻¹ = weightPoly 0 p σ := by
  unfold weightPoly
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun l => ?_, fun l hl => ?_⟩
    · have := h1 (σ l); simpa using this.symm
    · have := h2 l hl; rw [Equiv.Perm.inv_eq_iff_eq] at this; exact this.symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun l => ?_, fun l hl => ?_⟩
    · have := h1 (σ⁻¹ l); simpa using this.symm
    · have := h2 l hl; rw [Equiv.Perm.inv_eq_iff_eq]; exact this.symm

/-- The function `borelWeight z y` on the permutations, for `z = 0`. -/
@[expose] public def classWeight (n : ℕ) (y : Fin p → ℂ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  borelWeight (0 : Fin n → ℂ) y σ

/-- The function `classWeight n y` is invariant under conjugation. -/
public lemma classWeight_conj (y : Fin p → ℂ) (σ τ : Equiv.Perm (Fin n)) :
    classWeight n y (τ * σ * τ⁻¹) = classWeight n y σ := by
  rw [classWeight, classWeight, borelWeight, borelWeight, weightPoly_zero_conj]

/-- The function `classWeight n y` has equal values at a permutation and at its inverse. -/
public lemma classWeight_inv (y : Fin p → ℂ) (σ : Equiv.Perm (Fin n)) :
    classWeight n y σ⁻¹ = classWeight n y σ := by
  rw [classWeight, classWeight, borelWeight, borelWeight, weightPoly_zero_inv]

/-! ### Monomial tuples -/

/-- The tuple of the monomials `X ^ e i`. -/
@[expose] public def monomials {P : ℕ} (e : Fin P → ℕ) : Fin P → ℂ[X] := fun i => X ^ e i

/-- If `n + ∑ c < P, c = ∑ i, e i`, the Wronskian of the `X ^ e i` is `det (e a ^ c) * X ^ n`. -/
public lemma wronskian_monomials {P : ℕ} (e : Fin P → ℕ)
    (hN : n + ∑ c : Fin P, (c : ℕ) = ∑ i, e i) :
    Wr (monomials e) = C (vandermonde fun a => (e a : ℂ)).det * X ^ n := by
  rw [← det_descFactorial, wronskian_eq_det, Matrix.det_apply', Matrix.det_apply', map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, mul_assoc]
  have h0 : (C (((Equiv.Perm.sign σ : ℤ) : ℂ)) : ℂ[X]) = ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) := by simp
  rw [h0]
  congr 1
  simp only [of_apply, monomials, map_prod]
  have h1 : ∀ i : Fin P, derivative^[(i : ℕ)] (X ^ e (σ i) : ℂ[X]) =
      C (((e (σ i)).descFactorial i : ℕ) : ℂ) * X ^ (e (σ i) - i) := by
    intro i
    rw [iterate_derivative_X_pow_eq_smul, smul_eq_C_mul]
  simp only [h1, Finset.prod_mul_distrib]
  by_cases hσ : ∀ i : Fin P, (i : ℕ) ≤ e (σ i)
  · congr 1
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have h2 : ∑ i : Fin P, (e (σ i) - (i : ℕ)) + ∑ c : Fin P, (c : ℕ) = ∑ i, e i := by
      rw [← Finset.sum_add_distrib, ← Equiv.sum_comp σ e]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hσ i)
    omega
  · push Not at hσ
    obtain ⟨i, hi⟩ := hσ
    have h2 : ∏ i : Fin P, (C (((e (σ i)).descFactorial i : ℕ) : ℂ) : ℂ[X]) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.descFactorial_of_lt hi]; simp)
    rw [h2, zero_mul, zero_mul]

/-- The Vandermonde determinant of strictly increasing natural numbers is real and positive. -/
public lemma vandermonde_natCast_pos {P : ℕ} {e : Fin P → ℕ} (he : StrictMono e) :
    ∃ r : ℝ, 0 < r ∧ (vandermonde fun a => (e a : ℂ)).det = r := by
  refine ⟨(vandermonde fun a => (e a : ℝ)).det, ?_, ?_⟩
  · rw [Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    rw [sub_pos]
    exact_mod_cast he (Finset.mem_Ioi.mp hj)
  · rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
    push_cast; rfl

/-- The subspace of the joint eigenvectors of `f` for `z = 0`. -/
@[expose] public def eigenSubmodule {P : ℕ} (f : Fin P → ℂ[X]) (n : ℕ) :
    Submodule ℂ (Equiv.Perm (Fin n) → ℂ) where
  carrier := {φ | IsJointEigenvector f n 0 φ}
  add_mem' := by
    intro φ ψ hφ hψ q a g hg w
    have h1 := hφ q a g hg w
    have h2 := hψ q a g hg w
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linear_combination h1 + h2
  zero_mem' := by intro q a g hg w; simp
  smul_mem' := by intro c φ hφ; exact hφ.smul c

/-- A nonzero `eigenSubmodule` if `P > 0`, `e` increases strictly, `n + ∑ c < P, c = ∑ i, e i`. -/
public lemma eigenSubmodule_monomials_ne_bot {P : ℕ} (hP : 0 < P) {e : Fin P → ℕ}
    (he : StrictMono e) (hN : n + ∑ c : Fin P, (c : ℕ) = ∑ i, e i) :
    eigenSubmodule (monomials e) n ≠ ⊥ := by
  have hW := wronskian_monomials e hN
  have hv := vandermonde_natCast_ne_zero he.injective
  have hW0 : Wr (monomials e) ≠ 0 := by
    rw [hW]; exact mul_ne_zero (by simpa using hv) (pow_ne_zero _ X_ne_zero)
  obtain ⟨m, z, φ, h1, h2, h3⟩ := exists_isJointEigenvector hP (monomials e) hW0
  have hz : z = 0 := by
    ext j
    have h4 := congrArg (eval (-z j)) h1
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero, hW,
      eval_mul, eval_C, eval_pow, eval_X] at h4
    have h5 := (mul_eq_zero.mp h4).resolve_left hv
    by_contra hne
    exact pow_ne_zero n (neg_ne_zero.mpr hne) h5
  have hm : m = n := by
    have h4 : (Wr (monomials e)).natDegree = m := by
      rw [h1, natDegree_C_mul (leadingCoeff_ne_zero.mpr hW0),
        natDegree_prod _ _ fun j _ => X_add_C_ne_zero _]
      simp
    rw [← h4, hW, natDegree_C_mul_X_pow _ _ hv]
  subst hm
  rw [hz] at h3
  exact (Submodule.ne_bot_iff _).mpr ⟨φ, h3, h2⟩

/-! ### Characters attached to exponents -/

/-- The centre of the complex group algebra of the symmetric group of `Fin n`. -/
public abbrev SymCenter (n : ℕ) := Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n)))

/-- The action of the centre on the functions on the group. -/
def symCenterAct (n : ℕ) : SymCenter n →ₐ[ℂ] Module.End ℂ (Equiv.Perm (Fin n) → ℂ) :=
  centerAct (G := Equiv.Perm (Fin n)) (Equiv.Perm (Fin n))

lemma colouringWeight_zero_eq_eval {q : ℕ} (a : Fin q → ℂ) (σ : Equiv.Perm (Fin n)) :
    colouringWeight (0 : Fin n → ℂ) a σ = MvPolynomial.eval a (weightPoly 0 q σ) :=
  (weightPoly_eval _ _ _).symm

lemma colouringWeight_zero_conj {q : ℕ} (a : Fin q → ℂ) (σ τ : Equiv.Perm (Fin n)) :
    colouringWeight (0 : Fin n → ℂ) a (τ * σ * τ⁻¹) = colouringWeight 0 a σ := by
  rw [colouringWeight_zero_eq_eval, colouringWeight_zero_eq_eval, weightPoly_zero_conj]

/-- The central element `∑ σ, classWeight n y σ • σ` of the group algebra. -/
@[expose] public def classWeightCenter (n : ℕ) (y : Fin p → ℂ) : SymCenter n :=
  ⟨ofFun (classWeight n y), ofFun_mem_center _ (classWeight_conj y)⟩

def colouringWeightCenter (n : ℕ) (a : Fin p → ℂ) :
    SymCenter n :=
  ⟨ofFun (colouringWeight (0 : Fin n → ℂ) a), ofFun_mem_center _ (colouringWeight_zero_conj a)⟩

/-- The action of `classWeightCenter`. -/
lemma symCenterAct_classWeightCenter (y : Fin p → ℂ) (φ : Equiv.Perm (Fin n) → ℂ)
    (w : Equiv.Perm (Fin n)) :
    symCenterAct n (classWeightCenter n y) φ w = ∑ σ, classWeight n y σ * φ (σ * w) := by
  rw [symCenterAct, classWeightCenter, centerAct_ofFun _ _ (classWeight_conj y),
    ← Equiv.sum_comp (Equiv.inv _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [classWeight_inv]

lemma symCenterAct_colouringWeightCenter (a : Fin p → ℂ) (φ : Equiv.Perm (Fin n) → ℂ)
    (w : Equiv.Perm (Fin n)) :
    symCenterAct n (colouringWeightCenter n a) φ w =
      ∑ σ, colouringWeight (0 : Fin n → ℂ) a σ * φ (σ * w) := by
  rw [symCenterAct, colouringWeightCenter, centerAct_ofFun _ _ (colouringWeight_zero_conj a),
    ← Equiv.sum_comp (Equiv.inv _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.inv_apply, inv_inv, colouringWeight_zero_eq_eval, weightPoly_zero_inv,
    ← colouringWeight_zero_eq_eval]; rfl

lemma symCenterAct_mem_eigenSubmodule {P : ℕ} (f : Fin P → ℂ[X]) (h : SymCenter n)
    (φ : Equiv.Perm (Fin n) → ℂ) (hφ : φ ∈ eigenSubmodule f n) :
    symCenterAct n h φ ∈ eigenSubmodule f n := by
  intro q a g hg w
  have h1 : (Wr f).leadingCoeff • symCenterAct n (colouringWeightCenter n a) φ =
      (Wr g).eval 0 • φ := by
    ext w
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [symCenterAct_colouringWeightCenter]; exact hφ q a g hg w
  have h2 : symCenterAct n (colouringWeightCenter n a) (symCenterAct n h φ) =
      symCenterAct n h (symCenterAct n (colouringWeightCenter n a) φ) := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
  rw [← symCenterAct_colouringWeightCenter, h2]
  have h3 := congrArg (symCenterAct n h) h1
  rw [map_smul, map_smul] at h3
  have := congrFun h3 w
  simpa using this

/-- The character of the centre attached to a strictly increasing sequence of exponents. -/
lemma exists_character_of_strictMono {P : ℕ} (hP : 0 < P) {e : Fin P → ℕ} (he : StrictMono e)
    (hN : n + ∑ c : Fin P, (c : ℕ) = ∑ i, e i) :
    ∃ χ : SymCenter n →ₐ[ℂ] ℂ, ∀ (q p : ℕ) (hqp : q + p = P) (y : Fin p → ℂ),
        (vandermonde fun a => (e a : ℂ)).det * χ (classWeightCenter n y) =
          evalDet (fun i => monomials e (Fin.cast hqp i)) y := by
  obtain ⟨φ, hφ, hφ0, χ, hχ⟩ := exists_center_eigenvector (symCenterAct n)
      (eigenSubmodule (monomials e) n)
    (eigenSubmodule_monomials_ne_bot hP he hN) (fun h φ hφ =>
      symCenterAct_mem_eigenSubmodule _ h φ hφ)
  refine ⟨χ, fun q p hqp y => ?_⟩
  subst hqp
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hφ0
  have h1 := borelWeight_eigen (monomials e) hφ y w
  have h2 := congrFun (hχ (classWeightCenter n y)) w
  rw [symCenterAct_classWeightCenter, Pi.smul_apply, smul_eq_mul] at h2
  have h3 : (Wr (monomials e)).leadingCoeff = (vandermonde fun a => (e a : ℂ)).det := by
    rw [wronskian_monomials e hN, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
  rw [h3] at h1
  change _ * ∑ σ, classWeight n y σ * φ (σ * w) = _ at h1
  rw [h2, ← mul_assoc] at h1
  exact mul_right_cancel₀ hw h1

variable {p n : ℕ}

/-- For `q = 0`, the evaluation determinant is the determinant of the matrix `(f i (y j))`. -/
public lemma evalDet_zero (f : Fin p → ℂ[X]) (y : Fin p → ℂ) :
    evalDet (q := 0) (fun i => f (Fin.cast (Nat.zero_add p) i)) y =
      (Matrix.of fun i j => (f i).eval (y j)).det := by
  rw [evalDet, ← Matrix.det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin p)).symm]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, of_apply, Equiv.emptySum_symm_apply, Sum.elim_inr,
    Function.iterate_zero, id]
  congr 2
  ext; simp

/-- Proportional nonzero alternants with strictly increasing exponents have the same exponents. -/
lemma eq_of_alternant_eq {P : ℕ} {e e' : Fin P → ℕ} (he : StrictMono e) (he' : StrictMono e')
    {c c' : ℂ} (hc : c ≠ 0)
    (h : ∀ y : Fin P → ℂ, c * (Matrix.of fun i j => y j ^ e i).det =
      c' * (Matrix.of fun i j => y j ^ e' i).det) : e = e' := by
  let A : (Fin P → ℕ) → MvPolynomial (Fin P) ℂ := fun e =>
    (Matrix.of fun i j : Fin P => (MvPolynomial.X j : MvPolynomial (Fin P) ℂ) ^ e i).det
  have hAe : ∀ e y, MvPolynomial.eval y (A e) = (Matrix.of fun i j => y j ^ e i).det := by
    intro e y
    simp only [A]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  have h1 : MvPolynomial.C c * A e = MvPolynomial.C c' * A e' := by
    apply MvPolynomial.funext
    intro y
    rw [map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, hAe, hAe, h]
  have hco : ∀ (d m : Fin P → ℕ), (A d).coeff (Finsupp.equivFunOnFinite.symm m) =
      ∑ σ : Equiv.Perm (Fin P), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        if (fun j => d (σ j)) = m then 1 else 0 := by
    intro d m
    simp only [A]
    rw [Matrix.det_apply', MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 : ∏ j, (MvPolynomial.X j : MvPolynomial (Fin P) ℂ) ^ d (σ j) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => d (σ j)) 1 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    have h3 : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin P) ℂ)) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
    simp only [of_apply]
    rw [h2, h3, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    congr 1
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have h2 : (MvPolynomial.C c * A e).coeff (Finsupp.equivFunOnFinite.symm e) =
      (MvPolynomial.C c' * A e').coeff (Finsupp.equivFunOnFinite.symm e) := by rw [h1]
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, hco, hco] at h2
  have h3 : ∑ σ : Equiv.Perm (Fin P), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (if (fun j => e (σ j)) = e then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro σ _ hσ
      rw [ite_eq_right, mul_zero]
      intro h4
      exact hσ (Equiv.ext fun j => he.injective (congrFun h4 j))
    · simp
  rw [h3, mul_one] at h2
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin P), (fun j => e' (σ j)) = e := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero (fun σ _ => by rw [ite_eq_right (hcon σ), mul_zero]), mul_zero] at h2
    exact hc h2
  rw [← StrictMono.range_inj_of_wellFoundedLT he he', ← hσ]
  exact σ.surjective.range_comp e'

/-- At increasing positive points, the evaluation determinant of a tuple of monomials with strictly
increasing exponents is nonnegative. -/
lemma evalDet_monomials_nonneg {q : ℕ} {e : Fin (q + p) → ℕ} (he : StrictMono e) (y : Fin p → ℝ)
    (hy0 : ∀ j, 0 < y j) (hy : StrictMono y) :
    ∃ r : ℝ, 0 ≤ r ∧ evalDet (monomials e) (fun j => (y j : ℂ)) = r := by
  have hge : ∀ (m : ℕ) (hm : m < q + p), m ≤ e ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ihm =>
      intro hm
      have h5 := ihm (by omega)
      have h6 : e ⟨m, by omega⟩ < e ⟨m + 1, hm⟩ := he (by rw [Fin.lt_def]; simp)
      omega
  by_cases hA : ∀ i : Fin q, e (Fin.castAdd p i) = i
  · -- block diagonal
    set d : Fin p → ℕ := fun i => e (Fin.natAdd q i) - q with hd
    have hdq : ∀ i : Fin p, q ≤ e (Fin.natAdd q i) := fun i =>
      (Nat.le_add_right q i).trans (hge _ _)
    have hdm : StrictMono d := by
      intro i j hij
      have h1 : e (Fin.natAdd q i) < e (Fin.natAdd q j) := he (by
        rw [Fin.lt_def] at hij ⊢; simpa using hij)
      have h2 := hdq i
      simp only [hd]; omega
    have hgv := det_pow_pos d hdm y hy0 hy
    refine ⟨(∏ i : Fin q, ((i : ℕ).factorial : ℝ)) *
      ((∏ i : Fin p, ((e (Fin.natAdd q i)).descFactorial q : ℝ)) *
        (Matrix.of fun i j : Fin p => y j ^ d i).det), by positivity, ?_⟩
    have hM : (Matrix.of fun (i c : Fin q ⊕ Fin p) => Sum.elim
        (fun c : Fin q => (derivative^[(c : ℕ)] (monomials e (finSumFinEquiv i))).eval 0)
        (fun j : Fin p => (derivative^[q] (monomials e (finSumFinEquiv i))).eval (y j : ℂ)) c) =
        fromBlocks (diagonal fun i : Fin q => ((i : ℕ).factorial : ℂ)) 0 0
          (Matrix.of fun i j : Fin p => ((e (Fin.natAdd q i)).descFactorial q : ℂ) *
            (y j : ℂ) ^ d i) := by
      ext i c
      rcases i with i | i <;> rcases c with c | c
      · simp only [of_apply, Sum.elim_inl, monomials, finSumFinEquiv_apply_left,
          iterate_derivative_X_pow_eval_zero, hA, fromBlocks_apply₁₁, diagonal_apply, Fin.ext_iff,
          eq_comm]
      · simp only [of_apply, Sum.elim_inr, monomials, finSumFinEquiv_apply_left, hA,
          fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [iterate_derivative_eq_zero (by rw [natDegree_X_pow]; exact i.isLt), eval_zero]
      · simp only [of_apply, Sum.elim_inl, monomials, finSumFinEquiv_apply_right,
          iterate_derivative_X_pow_eval_zero, fromBlocks_apply₂₁, Matrix.zero_apply]
        have h0 : (c : ℕ) ≠ e (Fin.natAdd q i) := by
          have := hdq i; have := c.isLt; omega
        simp [h0]
      · simp only [of_apply, Sum.elim_inr, monomials, finSumFinEquiv_apply_right,
          fromBlocks_apply₂₂, hd]
        rw [iterate_derivative_X_pow_eq_smul]
        simp
    rw [evalDet, hM, Matrix.det_fromBlocks_zero₁₂, det_diagonal]
    have h2 : (Matrix.of fun i j : Fin p => ((e (Fin.natAdd q i)).descFactorial q : ℂ) *
        (y j : ℂ) ^ d i).det = (∏ i : Fin p, ((e (Fin.natAdd q i)).descFactorial q : ℂ)) *
          (Matrix.of fun i j : Fin p => (y j : ℂ) ^ d i).det := by
      rw [← Matrix.det_mul_column]; rfl
    have h3 : (Matrix.of fun i j : Fin p => (y j : ℂ) ^ d i).det =
        (((Matrix.of fun i j : Fin p => y j ^ d i).det : ℝ) : ℂ) := by
      have := RingHom.map_det Complex.ofRealHom (Matrix.of fun i j : Fin p => y j ^ d i)
      rw [Complex.ofRealHom_eq_coe] at this
      rw [this]
      congr 1
      ext i j; simp
    rw [h2, h3]
    push_cast; rfl
  · -- the first `q` columns have too few nonzero rows
    refine ⟨0, le_rfl, ?_⟩
    push Not at hA
    obtain ⟨i₀, hi₀⟩ := hA
    have hi₁ : (i₀ : ℕ) < e (Fin.castAdd p i₀) :=
      lt_of_le_of_ne (hge i₀ (by have := i₀.isLt; omega)) hi₀.symm
    rw [evalDet, Matrix.det_apply', Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun σ _ => ?_
    suffices h : ∃ c : Fin q, e (finSumFinEquiv (σ (Sum.inl c))) ≠ c by
      obtain ⟨c, hc⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl c)), mul_zero]
      simp only [of_apply, Sum.elim_inl, monomials, iterate_derivative_X_pow_eval_zero]
      exact ite_eq_right (fun h => hc h.symm)
    by_contra hcon
    push Not at hcon
    -- `c ↦ row` maps `{0, …, i₀}` injectively into `{0, …, i₀ - 1}`
    have hlt : ∀ c : Fin (i₀ + 1), (c : ℕ) < q := fun c => by
      have := c.isLt
      have := i₀.isLt
      omega
    have h1 : ∀ c : Fin (i₀ + 1),
        (finSumFinEquiv (σ (Sum.inl ⟨c, hlt c⟩)) : Fin (q + p)) < Fin.castAdd p i₀ := by
      intro c
      rw [← he.lt_iff_lt, hcon]
      have := c.isLt
      simp only; omega
    have h2 := Fintype.card_le_of_injective (fun c : Fin (i₀ + 1) =>
      (⟨(finSumFinEquiv (σ (Sum.inl ⟨c, hlt c⟩)) : Fin (q + p)), by
        have := h1 c; rw [Fin.lt_def] at this; simpa using this⟩ : Fin i₀)) (by
      intro c c' hcc
      simp only [Fin.mk.injEq] at hcc
      have h3 := σ.injective (finSumFinEquiv.injective (Fin.ext hcc))
      simp only [Sum.inl.injEq, Fin.mk.injEq] at h3
      exact Fin.ext h3)
    simp at h2

/-- For `P > n`, every character of the centre is attached to a strictly increasing sequence of `P`
exponents. -/
lemma exists_strictMono_of_character (P : ℕ) (hP : n < P) (χ : SymCenter n →ₐ[ℂ] ℂ) :
    ∃ e : Fin P → ℕ, StrictMono e ∧ ∀ (q p : ℕ) (hqp : q + p = P) (y : Fin p → ℂ),
      (vandermonde fun a => (e a : ℂ)).det * χ (classWeightCenter n y) =
        evalDet (fun i => monomials e (Fin.cast hqp i)) y := by
  classical
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hsum : ∀ π : (Fintype.card (Fin n)).Partition,
      n + ∑ c : Fin P, (c : ℕ) = ∑ i, partitionExponent P π i := by
    intro π
    have := partitionExponent_sum (P := P) π (by rw [hcard]; exact hP.le)
    exact (congrArg (· + ∑ c : Fin P, (c : ℕ)) hcard.symm).trans this
  choose X hX using fun π : (Fintype.card (Fin n)).Partition =>
    exists_character_of_strictMono (Nat.zero_lt_of_lt hP) (partitionExponent_strictMono P π)
      (hsum π)
  have hinj : Function.Injective X := by
    intro π π' h
    apply partitionExponent_injective (by rw [hcard]; exact hP.le : Fintype.card (Fin n) ≤ P)
    apply eq_of_alternant_eq (partitionExponent_strictMono P π) (partitionExponent_strictMono P π')
      (c := (vandermonde fun a => (partitionExponent P π' a : ℂ)).det)
      (c' := (vandermonde fun a => (partitionExponent P π a : ℂ)).det)
      (vandermonde_natCast_ne_zero (partitionExponent_strictMono P π').injective)
    intro y
    have h1 := hX π 0 P (Nat.zero_add P) y
    have h2 := hX π' 0 P (Nat.zero_add P) y
    rw [evalDet_zero] at h1 h2
    simp only [monomials, eval_pow, eval_X] at h1 h2
    rw [← h1, ← h2, h]; ring
  have hsurj : Function.Surjective X := by
    have h1 : Nat.card (SymCenter n →ₐ[ℂ] ℂ) ≤ Nat.card (Fintype.card (Fin n)).Partition := by
      refine (card_algHom_le_finrank ℂ (SymCenter n) ℂ).trans ?_
      exact (finrank_center_perm n).le
    exact (hinj.bijective_of_nat_card_le h1).2
  obtain ⟨π, rfl⟩ := hsurj χ
  exact ⟨partitionExponent P π, partitionExponent_strictMono P π, hX π⟩

/-- If `0 < y 0 < ⋯ < y (p - 1)`, characters are real and nonnegative at `classWeightCenter n y`. -/
public lemma character_classWeight_nonneg (χ : SymCenter n →ₐ[ℂ] ℂ) (y : Fin p → ℝ)
    (hy0 : ∀ j, 0 < y j) (hy : StrictMono y) :
    ∃ r : ℝ, 0 ≤ r ∧ χ (classWeightCenter n fun j => (y j : ℂ)) = r := by
  obtain ⟨e, he, h⟩ := exists_strictMono_of_character (n + 1 + p) (by omega) χ
  obtain ⟨r, hr, hr'⟩ := evalDet_monomials_nonneg he y hy0 hy
  obtain ⟨v, hv, hv'⟩ := vandermonde_natCast_pos he
  have h1 := h (n + 1) p rfl (fun j => (y j : ℂ))
  simp only [Fin.cast_eq_self] at h1
  rw [hv', hr'] at h1
  refine ⟨r / v, by positivity, ?_⟩
  have : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  push_cast
  field_simp
  linear_combination h1

end SecantConjecture

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.LowerToeplitz
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# The Schur–Cohn matrix and stability in the open unit disk

We factor the bivariate Schur–Cohn kernel one root at a time. Each root $r$ contributes a
weight $1-|r|^2$. When all the roots are inside the disk the coefficient columns form a
basis, without requiring distinct roots. Conversely a positive definite kernel forces an
invertible coefficient matrix and hence strictly positive weights.
-/

public section

open Polynomial Finset Matrix
open scoped ComplexOrder

namespace Polynomial

/-- **Hermitian Schur–Cohn matrix.** For $p(z)=\sum_{j=0}^n p_jz^j$, form the lower triangular
Toeplitz matrices $F,G$ of order $n$ with first columns $(\overline{p_n},\ldots,\overline{p_1})$
and $(p_0,\ldots,p_{n-1})$. The matrix is $FF^*-GG^*$, without monic normalization.

Source: Y. Bistritz, *Reflections on Schur-Cohn matrices and Jury-Marden tables and
classification of related unit circle zero location criteria*, Circuits Systems Signal Process.
15 (1996), 111–136, [DOI](https://doi.org/10.1007/BF01187696),
[author's version](https://www.eng.tau.ac.il/~bistritz/1996%20SCMJ%20(preprint)%20.pdf),
§2, (5), p. 4, crediting Fujiwara for the matrix of the Schur–Cohn form. -/
@[expose] noncomputable def schurCohnMatrix (p : ℂ[X]) :
    Matrix (Fin p.natDegree) (Fin p.natDegree) ℂ :=
  let n := p.natDegree
  let T (a : ℕ → ℂ) := (lowerToeplitz a).submatrix (Fin.val : Fin n → ℕ) (Fin.val : Fin n → ℕ)
  let F := T fun k ↦ star (p.coeff (n - k))
  let G := T p.coeff
  F * Fᴴ - G * Gᴴ

namespace SchurCohn

private abbrev P := ℂ[X]
private abbrev Biv := P[X]
private noncomputable def adj (p : P) := p.reverse.map (starRingEnd ℂ)
private noncomputable def outer (p : P) : Biv := p.map C * C (p.map (starRingEnd ℂ))
private noncomputable abbrev Z : Biv := X * C (X : P)
private noncomputable abbrev sc (a : ℂ) : Biv := C (C a)
private noncomputable abbrev factor (r : ℂ) : P := 1 - C (star r) * X
private abbrev Stable (p : P) := ∀ z, p.IsRoot z → ‖z‖ < 1

private lemma outer_coeff (p : P) (i j : ℕ) : ((outer p).coeff i).coeff j =
    p.coeff i * star (p.coeff j) := by simp [outer, coeff_mul_C, coeff_map, coeff_C_mul]

private lemma outer_mul (p q : P) : outer (p * q) = outer p * outer q := by
  simp [outer, Polynomial.map_mul]; ring

private lemma adj_mul (p q : P) : adj (p * q) = adj p * adj q := by
  simp [adj, reverse_mul_of_domain, Polynomial.map_mul]

private lemma adj_linear (r : ℂ) : adj (X - C r) = factor r := by
  simp [adj, reverse, reflect_sub, reflect_C, factor, Polynomial.map_sub]

private lemma linear_diff (r : ℂ) : outer (factor r) - outer (X - C r) =
    (1 - Z) * sc ((1 - ‖r‖^2 : ℝ) : ℂ) := by
  have h : sc r * sc (star r) = sc ((‖r‖ ^ 2 : ℝ) : ℂ) := by
    simp only [← map_mul]; apply congrArg sc
    change r * (starRingEnd ℂ) r = _
    rw [Complex.ofReal_pow]; exact Complex.mul_conj' r
  simp only [outer, factor, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, map_sub, map_one, map_mul, starRingEnd_apply, star_star,
    sc, Z, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] at h ⊢
  linear_combination (1 - X * C X) * (-h)

private lemma factor_ne (r : ℂ) : factor r ≠ 0 := by
  intro h; have := congrArg (fun p : P ↦ p.eval 0) h; simp [factor] at this

private lemma degree_factor (r : ℂ) : (factor r).natDegree ≤ 1 :=
  (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans_eq natDegree_X))

-- A coefficient representation of the numerator, together with independence exactly where
-- needed for the stable direction. No denominators or genericity conditions occur here.
private lemma representation (n : ℕ) (p : P) (hp : p ≠ 0) (hn : p.natDegree = n) :
    ∃ (u : Fin n → P) (w : Fin n → ℝ),
      (∀ j, (u j).natDegree < n) ∧
      outer (adj p) - outer p = (1 - Z) * ∑ j, sc (w j) * outer (u j) ∧
      ((∀ j, 0 < w j) ↔ Stable p) ∧
      (Stable p → ∀ c : Fin n → ℂ, (∑ j, C (c j) * u j) = 0 → c = 0) := by
  induction n generalizing p with
  | zero =>
    have e := eq_C_of_natDegree_eq_zero hn
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ?_, ?_, fun _ _ _ ↦ Subsingleton.elim ..⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      conv_lhs => rw [e]
      simp [outer, adj, reverse, reflect_C, Polynomial.map_C, mul_comm]
    · refine ⟨fun _ z hz ↦ ?_, fun _ i ↦ i.elim0⟩
      apply False.elim; apply hp; rw [e] at hz ⊢; simpa [IsRoot] using hz
  | succ n ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp, hn]; exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨q, eq⟩ := dvd_iff_isRoot.mpr hr
    have qne : q ≠ 0 := fun e ↦ hp (by simp [eq, e])
    have qn : q.natDegree = n := by
      rw [eq, natDegree_mul (X_sub_C_ne_zero _) qne, natDegree_X_sub_C] at hn; omega
    obtain ⟨u,w,du,kernel,positive,indep⟩ := ih q qne qn
    have st : Stable p ↔ ‖r‖ < 1 ∧ Stable q := by
      constructor
      · intro h; exact ⟨h _ hr, fun z hz ↦ h _ (by rw [eq]; simp [IsRoot, hz.eq_zero])⟩
      · rintro ⟨h,s⟩ z hz; rw [eq, IsRoot.def, eval_mul, mul_eq_zero] at hz
        rcases hz with e | e
        · have ez : z = r := sub_eq_zero.mp (by simpa using e)
          rwa [ez]
        · exact s _ e
    -- Add the new column q and multiply all old columns by 1 - conj(r) X.
    let v : Fin (n + 1) → P := Fin.cons q (fun j ↦ factor r * u j)
    let d : Fin (n + 1) → ℝ := Fin.cons (1 - ‖r‖^2) w
    refine ⟨v,d, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [v, qn]
      · change (factor r * u j).natDegree < n + 1
        have bound : (factor r * u j).natDegree ≤ _ := natDegree_mul_le
        have := degree_factor r; have := du j; omega
    · rw [eq, adj_mul, adj_linear, outer_mul, outer_mul, Fin.sum_univ_succ]
      simp only [d, v, Fin.cons_zero, Fin.cons_succ, outer_mul]
      have term : (∑ j, sc (w j) * (outer (factor r) * outer (u j))) =
          outer (factor r) * ∑ j, sc (w j) * outer (u j) := by
        rw [Finset.mul_sum]; apply sum_congr rfl; intro _ _; ring
      rw [term]; linear_combination outer (factor r) * kernel + outer q * linear_diff r
    · rw [Fin.forall_fin_succ, st, ← positive]
      simp only [d, Fin.cons_zero, Fin.cons_succ]; constructor
      · rintro ⟨a,b⟩; exact ⟨by nlinarith [norm_nonneg r],b⟩
      · rintro ⟨a,b⟩; exact ⟨by nlinarith [sq_lt_sq' (by linarith [norm_nonneg r]) a],b⟩
    · intro stable c rel
      obtain ⟨rs,qs⟩ := st.mp stable
      let S := ∑ j : Fin n, C (c j.succ) * u j
      have e : C (c 0) * q + factor r * S = 0 := by
        rw [Fin.sum_univ_succ] at rel
        simp only [v, Fin.cons_zero, Fin.cons_succ] at rel
        convert rel using 1; dsimp [S]; rw [Finset.mul_sum]; congr 1
        apply sum_congr rfl; intro _ _; ring
      -- Isolate the new column by evaluation at the reflected root. At r = 0,
      -- comparing leading coefficients replaces evaluation at infinity.
      have c0 : c 0 = 0 := by
        by_cases r0 : r = 0
        · have top : S.coeff n = 0 := by
            simp [S, coeff_C_mul, fun i ↦ coeff_eq_zero_of_natDegree_lt (du i)]
          have := congrArg (fun f : P ↦ f.coeff n) e
          have lead : q.coeff n ≠ 0 := qn ▸ leadingCoeff_ne_zero.mpr qne
          simpa [r0, factor, coeff_C_mul, top, lead] using this
        · let z := (star r)⁻¹
          have zr : 1 < ‖z‖ := by simp [z, one_lt_inv₀, norm_pos_iff.mpr r0, rs]
          have nz : q.eval z ≠ 0 := fun hz ↦ (qs _ hz).not_gt zr
          have fz : (factor r).eval z = 0 := by simp [factor, z, r0]
          have := congrArg (fun f : P ↦ f.eval z) e
          simpa [fz, nz] using this
      rw [c0, map_zero, zero_mul, zero_add] at e
      have cs := indep qs (fun j ↦ c j.succ) ((mul_eq_zero.mp e).resolve_left (factor_ne r))
      funext i; exact Fin.cases c0 (fun j ↦ congrFun cs j) i

-- The coefficient of the finite geometric series of diagonal shifts is the dot product of
-- the corresponding rows of the triangular convolution matrix.
private lemma factorization {n : ℕ} {p : P} (hn : p.natDegree = n)
    (u : Fin n → P) (w : Fin n → ℝ)
    (eq : outer (adj p) - outer p = (1 - Z) * ∑ j, sc (w j) * outer (u j)) :
    let T (a : ℕ → ℂ) := (lowerToeplitz a).submatrix (Fin.val : Fin n → ℕ) (Fin.val : Fin n → ℕ)
    let F := T fun k ↦ star (p.coeff (n - k))
    let G := T p.coeff
    let V : Matrix (Fin n) (Fin n) ℂ := of fun i j ↦ (u j).coeff i
    F * Fᴴ - G * Gᴴ = V * diagonal (fun j ↦ (w j : ℂ)) * Vᴴ := by
  intro T F G V
  let W := ∑ j, sc (w j) * outer (u j)
  have geo : (∑ k ∈ range n, Z ^ k) * (outer (adj p) - outer p) = W - Z ^ n * W := by
    rw [eq]; change _ * ((1 - Z) * W) = _; rw [← mul_assoc]
    have ident (k : ℕ) : (∑ a ∈ range k, Z ^ a) * (1 - Z) = 1 - Z ^ k := by
      induction k with
      | zero => simp
      | succ m ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
    rw [ident]; ring
  let get (i j : ℕ) (b : Biv) := (b.coeff i).coeff j
  have shift (i j k : ℕ) (b : Biv) : get i j (Z ^ k * b) =
      if k ≤ i ∧ k ≤ j then get (i - k) (j - k) b else 0 := by
    have zz : Z ^ k * b = (X : Biv) ^ k * (C ((X : P) ^ k) * b) := by
      rw [map_pow, ← mul_assoc, ← mul_pow]
    rw [zz]; dsimp only [get]; rw [coeff_X_pow_mul']
    by_cases hi : k ≤ i <;> by_cases hj : k ≤ j <;>
      simp only [hi, hj, and_self, false_and, and_false, ↓reduceIte, coeff_C_mul,
        coeff_X_pow_mul', coeff_zero]
  have calcGram (v : P) (i j : Fin n) :
      (T v.coeff * (T v.coeff)ᴴ) i j = get i j ((∑ k ∈ range n, Z ^ k) * outer v) := by
    simp only [Finset.sum_mul, get, finsetSum_coeff, Matrix.mul_apply, conjTranspose_apply]
    rw [← Fin.sum_univ_eq_sum_range]; apply sum_congr rfl; intro k _
    have e := shift i j k (outer v)
    dsimp [get] at e; rw [e]; simp only [outer_coeff, T, submatrix_apply, lowerToeplitz]
    split_ifs <;> simp_all
  have reverseT : T (adj p).coeff = F := by
    ext i j; change (if _ then _ else _) = (if _ then _ else _)
    split_ifs with le
    · simp [adj, coeff_map, coeff_reverse, hn, revAt_le (show i.val - j.val ≤ n by omega)]
    · rfl
  ext i j; rw [Matrix.sub_apply, ← reverseT, calcGram, calcGram]
  let a := (∑ k ∈ range n, Z ^ k) * outer (adj p)
  let b := (∑ k ∈ range n, Z ^ k) * outer p
  rw [mul_sub] at geo
  have e : get i j a - get i j b = get i j W - get i j (Z ^ n * W) := by
    simpa only [a, b, get, coeff_sub] using congrArg (get i j) geo
  rw [shift, ite_eq_right (fun h ↦ i.isLt.not_ge h.1), sub_zero] at e
  change get i j a - get i j b = _; rw [e]
  rw [Matrix.mul_apply]
  simp only [W, get, finsetSum_coeff, sc, coeff_C_mul, outer_coeff,
    Matrix.mul_diagonal, V, of_apply, conjTranspose_apply]
  apply sum_congr rfl; intro k _; ring

end SchurCohn

open SchurCohn in
/-- **Schur–Cohn criterion for the open unit disk.** For a nonzero complex polynomial $p$,
the Schur–Cohn matrix is positive definite if and only if every zero $z$
satisfies $|z|<1$. No assumption on multiplicities or on nonvanishing principal minors is needed.

Source: H. Dym and N. Young, *A Schur-Cohn theorem for matrix polynomials*, Proc. Edinburgh
Math. Soc. 33 (1990), 337–366, [DOI](https://doi.org/10.1017/S0013091500004806), §1, p. 337.
They attribute the scalar positive-definiteness criterion to Schur and the extension counting
interior and exterior zeros to Cohn. The degree-zero case is included here.

Source: Y. Bistritz, *Reflections on Schur-Cohn matrices and Jury-Marden tables and
classification of related unit circle zero location criteria*, Circuits Systems Signal Process.
15 (1996), 111–136, [DOI](https://doi.org/10.1007/BF01187696),
[author's version](https://www.eng.tau.ac.il/~bistritz/1996%20SCMJ%20(preprint)%20.pdf),
§2, (5) p. 4 and (12) p. 6, for the matrix and its generating function. -/
theorem schurCohnMatrix_posDef_iff (p : ℂ[X]) (hp : p ≠ 0) :
    p.schurCohnMatrix.PosDef ↔ ∀ z, p.IsRoot z → ‖z‖ < 1 := by
  classical
  let n := p.natDegree
  obtain ⟨u,w,du,hker,hstable,indep⟩ := representation n p hp rfl
  let V : Matrix (Fin n) (Fin n) ℂ := of fun i j ↦ (u j).coeff i
  let W := diagonal (fun j ↦ (w j : ℂ))
  have eq : p.schurCohnMatrix = V * W * Vᴴ := factorization rfl u w hker
  have hw : W.PosDef ↔ ∀ j, 0 < w j := by simp [W, posDef_diagonal_iff]
  rw [eq]; constructor
  · intro hd
    have det := hd.isUnit
    rw [isUnit_iff_isUnit_det, det_mul, det_mul] at det
    have vunit : IsUnit V := (isUnit_iff_isUnit_det V).mpr <|
      (isUnit_iff_ne_zero.mpr fun z ↦ det.ne_zero (by simp [z]))
    exact hstable.mp (hw.mp (vunit.posDef_star_right_conjugate_iff.mp hd))
  · intro stable
    have inj : Function.Injective V.mulVec := by
      change Function.Injective V.mulVecLin; apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr; intro c hc
      change V *ᵥ c = 0 at hc
      apply indep stable c; ext k
      simp only [finsetSum_coeff, coeff_C_mul, coeff_zero]
      by_cases hk : k < n
      · have := congrFun hc ⟨k,hk⟩
        simpa [V, Matrix.mulVec, dotProduct, mul_comm] using this
      · exact sum_eq_zero fun j _ ↦ by
          rw [coeff_eq_zero_of_natDegree_lt ((du j).trans_le (by omega)), mul_zero]
    exact (mulVec_injective_iff_isUnit.mp inj).posDef_star_right_conjugate_iff.mpr
      (hw.mpr (hstable.mpr stable))

end Polynomial

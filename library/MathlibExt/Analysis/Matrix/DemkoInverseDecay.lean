/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Off-diagonal decay of inverses of banded positive definite matrices

A polynomial of degree $k$ cannot reach entries more than $kw$ diagonals away in a matrix
of half-bandwidth $w$. We build a degree-$k$ approximation to the reciprocal on the spectral
interval using three Chebyshev polynomials and apply the spectral theorem.
-/

public section

namespace Matrix
namespace InverseDecay

open Polynomial Polynomial.Chebyshev Finset
open scoped Norms.L2Operator

private noncomputable def residual (q : ℝ) (k : ℕ) : ℝ[X] :=
  T ℝ ((k : ℤ) + 1) - C (2 * q) * T ℝ k + C (q ^ 2) * T ℝ ((k : ℤ) - 1)

private lemma residual_degree (q : ℝ) (k : ℕ) : (residual q k).natDegree ≤ k + 1 := by
  apply (natDegree_add_le ..).trans; apply max_le
  · apply (natDegree_sub_le ..).trans; apply max_le
    · rw [natDegree_T]; omega
    · exact (natDegree_C_mul_le ..).trans (by rw [natDegree_T]; omega)
  · exact (natDegree_C_mul_le ..).trans (by rw [natDegree_T]; omega)

-- On the interval y = cos θ, the residual is a linear combination of cos(kθ) and sin(kθ).
-- Its two coefficients have squared norm (1 - 2q y + q²)².
private lemma residual_bound {q y : ℝ} (hq : 0 < q) (hy : y ∈ Set.Icc (-1) 1) (k : ℕ) :
    |(residual q k).eval y| ≤ 1 + q ^ 2 - 2 * q * y := by
  let θ := Real.arccos y
  have cy : Real.cos θ = y := Real.cos_arccos hy.1 hy.2
  let u := Real.cos ((k : ℝ) * θ)
  let v := Real.sin ((k : ℝ) * θ)
  let a := (1 + q ^ 2) * y - 2 * q
  let b := (q ^ 2 - 1) * Real.sin θ
  have uv : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have sc : y ^ 2 + Real.sin θ ^ 2 = 1 := cy ▸ Real.cos_sq_add_sin_sq θ
  have co : a ^ 2 + b ^ 2 = (1 + q ^ 2 - 2 * q * y) ^ 2 := by
    dsimp [a, b]; linear_combination (q ^ 2 - 1) ^ 2 * sc
  have val : (residual q k).eval y = u * a + v * b := by
    simp only [residual, eval_add, eval_sub, eval_mul, eval_C, ← cy, T_real_cos]
    push_cast; dsimp [u, v, a, b]
    rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, cy]; ring
  rw [val]
  have cs : (u * a + v * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    calc _ ≤ (u * a + v * b) ^ 2 + (u * b - v * a) ^ 2 := by
           nlinarith only [sq_nonneg (u * b - v * a)]
         _ = (u ^ 2 + v ^ 2) * (a ^ 2 + b ^ 2) := by ring
         _ = _ := by rw [uv, one_mul]
  have nonneg : 0 ≤ 1 + q ^ 2 - 2 * q * y := by
    nlinarith [sq_nonneg (1 - q), mul_nonneg hq.le (sub_nonneg.mpr hy.2)]
  rw [← sq_le_sq₀ (abs_nonneg _) nonneg, sq_abs, ← co]; exact cs

private lemma texterior {q : ℝ} (hq : 0 < q) (k : ℤ) :
    (T ℝ k).eval ((q + q⁻¹) / 2) = (q ^ k + (q ^ k)⁻¹) / 2 := by
  rw [← Real.cosh_log hq, T_real_cosh, Real.cosh_eq, Real.exp_neg]
  have exp : Real.exp ((k : ℝ) * Real.log q) = q ^ k := by
    cases k with
    | ofNat n => simp [Real.exp_nat_mul, Real.exp_log hq]
    | negSucc n =>
      rw [zpow_negSucc, show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
        Int.cast_neg, Int.cast_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hq]
  rw [exp]

private lemma residual_out {q : ℝ} (hq : 0 < q) (k : ℕ) :
    (residual q k).eval ((q + q⁻¹) / 2) = (1 - q ^ 2) ^ 2 / (2 * q ^ (k + 1)) := by
  simp only [residual, eval_add, eval_sub, eval_mul, eval_C, texterior hq,
    zpow_add₀ hq.ne', zpow_sub₀ hq.ne', zpow_one, zpow_natCast, pow_succ]
  field_simp; ring

private lemma approximation {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    let s := Real.sqrt (b / a)
    let q := (s - 1) / (s + 1)
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ x ∈ Set.Icc a b,
      |x⁻¹ - p.eval x| ≤ (1 + s) ^ 2 / (2 * b) * q ^ (k + 1) := by
  intro s q
  have hb := ha.trans hab
  have hs : s ^ 2 = b / a := Real.sq_sqrt (by positivity)
  have h1 : 1 < s := by
    have := Real.sqrt_nonneg (b / a)
    nlinarith [(lt_div_iff₀ ha).mpr (by linarith : 1 * a < b)]
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hqm : 0 < 1 - q ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hq1) (show 0 < 1 + q by positivity)]
  let L := b / (1 + q) ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have endB : b = L * (1 + q) ^ 2 := by dsimp [L]; field_simp
  have endA : a = L * (1 - q) ^ 2 := by
    have id : s ^ 2 * a = b := (eq_div_iff ha.ne').mp hs
    dsimp [L, q]; field_simp; nlinarith only [id]
  let Y : ℝ[X] := C (1 / (2 * q)) * (C (1 + q ^ 2) - C L⁻¹ * X)
  have yval (x : ℝ) : Y.eval x = (1 + q ^ 2 - x / L) / (2 * q) := by simp [Y, div_eq_mul_inv]; ring
  have y0 : Y.eval 0 = (q + q⁻¹) / 2 := by rw [yval]; field_simp; ring
  let c := 2 * q ^ (k + 1) / (1 - q ^ 2) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  let R := C c * (residual q k).comp Y
  have one : R.eval 0 = 1 := by
    simp only [R, eval_mul, eval_C, eval_comp, y0, residual_out hq]
    dsimp [c]; field_simp
  let p := (1 - R).divX
  refine ⟨p, ?_, ?_⟩
  · have dy : Y.natDegree ≤ 1 := by
      apply (natDegree_C_mul_le ..).trans; apply (natDegree_sub_le ..).trans; apply max_le (by simp)
      exact (natDegree_C_mul_le ..).trans (by simp)
    have dr : R.natDegree ≤ k + 1 := (natDegree_C_mul_le ..).trans <| natDegree_comp_le.trans
      ((Nat.mul_le_mul (residual_degree q k) dy).trans (by simp))
    have d := natDegree_sub_le_of_le (show (1 : ℝ[X]).natDegree ≤ k + 1 by simp) dr
    dsimp [p]; rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  · intro x hx
    have xp := ha.trans_le hx.1
    have ymem : Y.eval x ∈ Set.Icc (-1) 1 := by
      rw [yval]; constructor
      · apply (le_div_iff₀ (by positivity)).mpr
        have := (div_le_iff₀ hL).mpr (show x ≤ (1 + q) ^ 2 * L by
          rw [mul_comm, ← endB]; exact hx.2)
        nlinarith
      · apply (div_le_iff₀ (by positivity)).mpr
        have := (le_div_iff₀ hL).mpr (show (1 - q) ^ 2 * L ≤ x by
          rw [mul_comm, ← endA]; exact hx.1)
        nlinarith
    have ident : X * p = 1 - R := by
      have z : (1 - R).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; simp [one]
      have e := X_mul_divX_add (1 - R)
      rw [z, C_0, add_zero] at e; exact e
    have e := congrArg (Polynomial.eval x) ident
    simp only [eval_mul, eval_X, eval_sub, eval_one] at e
    have diff : x⁻¹ - p.eval x = R.eval x / x := by field_simp; linarith
    rw [diff, abs_div, abs_of_pos xp]
    apply (div_le_iff₀ xp).mpr
    simp only [R, eval_mul, eval_C, eval_comp, abs_mul, abs_of_pos hc]
    apply (mul_le_mul_of_nonneg_left (residual_bound hq ymem k) hc.le).trans
    have scale : 2 / ((1 - q ^ 2) ^ 2 * L) = (1 + s) ^ 2 / (2 * b) := by
      dsimp [L, q]; field_simp; ring_nf; field_simp [show s ≠ 0 by linarith]
    rw [← scale, yval]; apply le_of_eq; dsimp [c]; field_simp; ring

private lemma offband {n w : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, w < Nat.dist i.val j.val → A i j = 0) (k : ℕ) (i j : Fin n)
    (far : k * w < Nat.dist i.val j.val) : (A ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    have ne : i ≠ j := by rintro rfl; simp at far
    simp [ne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; apply sum_eq_zero; intro l _
    by_cases first : k * w < Nat.dist i.val l.val
    · rw [ih _ _ first, zero_mul]
    · have tri := Nat.dist.triangle_inequality i.val l.val j.val
      rw [Nat.succ_mul] at far; rw [h l j (by omega), mul_zero]

private lemma entry_le_op {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  let v : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j 1
  have hv : ‖v‖ = 1 := by simp [v]
  let y := (EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ v)
  have eq : y i = M i j := by
    change (M *ᵥ Pi.single j (1 : ℝ)) i = _; rw [mulVec_single_one]; rfl
  simpa only [Real.norm_eq_abs, eq, hv, mul_one] using (PiLp.norm_apply_le y i).trans
    (M.l2_opNorm_mulVec v)

private lemma error_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian)
    (p : ℝ[X]) {E : ℝ} (he : 0 ≤ E) (nz : ∀ k, h.eigenvalues k ≠ 0)
    (approx : ∀ k, |(h.eigenvalues k)⁻¹ - p.eval (h.eigenvalues k)| ≤ E) (i j : Fin n) :
    |(A⁻¹ - aeval A p) i j| ≤ E := by
  let ev := h.eigenvalues
  let U := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  let D : (Fin n → ℝ) →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ := diagonalAlgHom ..
  have spec : A = U (D ev) := h.spectral_theorem
  have inv : A⁻¹ = U (D (fun k ↦ (ev k)⁻¹)) := by
    apply inv_eq_left_inv; rw [spec, ← map_mul, ← map_mul]
    have e : (fun k ↦ (ev k)⁻¹) * ev = 1 := funext fun k ↦ inv_mul_cancel₀ (nz k)
    rw [e, map_one, map_one]
  have pol : aeval A p = U (D (fun k ↦ p.eval (ev k))) := by
    rw [spec, aeval_algHom_apply U, aeval_algHom_apply D, aeval_pi_apply]
    rfl
  apply (entry_le_op _ _ _).trans
  rw [inv, pol, ← map_sub, ← map_sub]
  change ‖Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal _)‖ ≤ E
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg he).mpr approx

end InverseDecay

open InverseDecay Polynomial in
/-- **Demko–Moss–Smith off-diagonal decay.** Let $A$ be a real symmetric positive definite
matrix of half-bandwidth $w>0$, with eigenvalues in $[a,b]$, $0<a<b$. Set $s=\sqrt{b/a}$
and $q=(s-1)/(s+1)$. For $i\ne j$,
$|(A^{-1})_{ij}|\le (1+s)^2/(2b)\,q^{|i-j|/w}$, with a real exponent.

Source: M. Benzi and M. Rinelli, *Refined decay bounds on the entries of spectral projectors
associated with sparse Hermitian matrices*, Linear Algebra Appl. 647 (2022), 1–30,
[DOI](https://doi.org/10.1016/j.laa.2022.04.005), read in
[arXiv:2110.11833v1](https://arxiv.org/pdf/2110.11833v1), §3.1, Theorem 3.2, (3.1) and
(3.3), p. 5, attributing the bound to Demko–Moss–Smith [11] (not read). The source takes
$a,b$ to be the extreme eigenvalues; the spectral-enclosure version is derived here. -/
theorem PosDef.abs_inv_apply_le_of_banded {n w : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hw : 0 < w) (band : ∀ i j, w < Nat.dist i.val j.val → A i j = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (spec : ∀ k, hA.isHermitian.eigenvalues k ∈ Set.Icc a b)
    (i j : Fin n) (hij : i ≠ j) :
    let s := Real.sqrt (b / a)
    |A⁻¹ i j| ≤ (1 + s) ^ 2 / (2 * b) * ((s - 1) / (s + 1)) ^ ((Nat.dist i.val j.val : ℝ) / w) := by
  intro s
  let d := Nat.dist i.val j.val
  have hd : 0 < d := Nat.dist_pos_of_ne (fun e ↦ hij (Fin.ext e))
  let k := (d - 1) / w
  have lo : k * w < d := (Nat.div_mul_le_self (d - 1) w).trans_lt (by omega)
  have hi : d ≤ (k + 1) * w := by
    have := Nat.mod_lt (d - 1) hw
    have := Nat.mod_add_div (d - 1) w
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k]; dsimp [k]; omega
  obtain ⟨p, deg, err⟩ := approximation ha hab k
  have zero : (aeval A p) i j = 0 := by
    rw [aeval_eq_sum_range, Matrix.sum_apply]; apply Finset.sum_eq_zero; intro l hl
    rw [Matrix.smul_apply, offband band l i j ((Nat.mul_le_mul_right w
      (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) deg)).trans_lt lo), smul_zero]
  have hb := ha.trans hab
  have hs : 1 < s := by
    have hsq : s ^ 2 = b / a := Real.sq_sqrt (by positivity)
    have := Real.sqrt_nonneg (b / a); nlinarith [(lt_div_iff₀ ha).mpr (by linarith : 1 * a < b)]
  let q := (s - 1) / (s + 1)
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have bound := error_entry hA.isHermitian p
    (E := (1 + s) ^ 2 / (2 * b) * q ^ (k + 1)) (by positivity)
    (fun l ↦ (ha.trans_le (spec l).1).ne') (fun l ↦ err _ (spec l)) i j
  rw [Matrix.sub_apply, zero, sub_zero] at bound; apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_ge hq hq1
  apply (div_le_iff₀ (by exact_mod_cast hw)).mpr; exact_mod_cast hi

end Matrix

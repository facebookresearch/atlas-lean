/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.Lemma

/-!
# Taylor coefficients of entire functions

Cauchy's estimate for the Taylor coefficients `coeff F s a = F⁽ᵃ⁾(s) / a!` of an entire function,
and a decomposition of the Taylor coefficients of `z ↦ F z * exp (δ (z - s))` into weighted pieces
bounded in norm by `3 M / 6ⁿ` under the hypotheses of `piece_est`.
-/

noncomputable section
namespace MatveevTwoLogsComplex.Internal.Taylor
open Finset Metric

/-- The `a`-th Taylor coefficient `F⁽ᵃ⁾(s) / a!` of `F` at `s`. -/
@[expose] public def coeff (F : ℂ → ℂ) (s : ℂ) (a : ℕ) : ℂ := iteratedDeriv a F s / a.factorial

-- The `n`-th term of the Taylor series of `F` at `0`.
private def term (F : ℂ → ℂ) (n : ℕ) (z : ℂ) := coeff F 0 n * z ^ n

/-- The Taylor polynomial of `F` at `0` with `L` terms. -/
public def trunc (F : ℂ → ℂ) (L : ℕ) := ∑ n ∈ range L, term F n

variable {F : ℂ → ℂ} {s δ : ℂ} {R M : ℝ} {L : ℕ}

/-- Cauchy's estimate for the Taylor coefficients of an entire function. -/
public lemma cauchy (hf : Differentiable ℂ F) (hR : 0 < R) (a : ℕ)
    (hb : ∀ z ∈ sphere s R, ‖F z‖ ≤ M) : ‖coeff F s a‖ ≤ M / R^a := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le a hR
    (hf.diffContOnCl) hb
  rw [coeff,norm_div,Complex.norm_natCast]
  have hfac : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ hfac]
  exact h.trans (le_of_eq (by ring))

private lemma terms (hf : Differentiable ℂ F) (hR : 0 < R) (hM : 0 ≤ M)
    (h : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M) {z : ℂ} (hz : 6 * ‖z‖ ≤ R) (n : ℕ) :
    ‖term F n z‖ ≤ M * (1/6)^n := by
  have h1 := cauchy (s := 0) hf hR n (M := M) (fun x hx => h x (le_of_eq (by simpa using hx)))
  rw [term,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ hR).mpr (by linarith)) _) hM

private lemma hasSum (hf : Differentiable ℂ F) (z : ℂ) : HasSum (fun n => term F n z) (F z) := by
  convert Complex.hasSum_taylorSeries_of_entire hf 0 z using 1
  funext n; simp [term,coeff,div_eq_mul_inv]; ring

private lemma trunc_bound (hf : Differentiable ℂ F) (hR : 0 < R) (hM : 0 ≤ M)
    (h : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M) {z : ℂ} (hz : 6 * ‖z‖ ≤ R) (L : ℕ) :
    ‖trunc F L z - F z‖ ≤ 2 * M / 6^L := by
  have hu := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num : (1:ℝ)/6 < 1)
    (terms hf hR hM h hz) (hasSum hf z) L
  rw [trunc,Finset.sum_apply]
  refine hu.trans ?_
  rw [div_pow,one_pow]
  field_simp
  linarith

/-- If `6 (‖s‖ + 1) ≤ R`, the circle of radius `1` around `s` lies in the disk `6 ‖z‖ ≤ R`. -/
public lemma in_disk (hs : 6 * (‖s‖ + 1) ≤ R) {z : ℂ} (hz : z ∈ sphere s 1) : 6 * ‖z‖ ≤ R := by
  rw [mem_sphere,dist_eq_norm] at hz
  linarith [norm_sub_norm_le z s]

/-- The function `z ↦ F z * exp (δ (z - s))`. -/
@[expose] public def twisted (F : ℂ → ℂ) (s δ : ℂ) (z : ℂ) := F z * Complex.exp (δ * (z-s))

private lemma twist_diff (hf : Differentiable ℂ F) (s δ : ℂ) :
    Differentiable ℂ (twisted F s δ) := by
  unfold twisted; fun_prop

private lemma term_diff (F : ℂ → ℂ) (n : ℕ) : Differentiable ℂ (term F n) := by
  unfold term; fun_prop

private lemma trunc_diff (F : ℂ → ℂ) (L : ℕ) : Differentiable ℂ (trunc F L) := by
  exact Differentiable.sum (fun n _ => term_diff F n)

private lemma err (hf : Differentiable ℂ F) (hR : 0 < R) (hM : 0 ≤ M)
    (h : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M) (hs : 6 * (‖s‖ + 1) ≤ R)
    (hd : 2 * ‖δ‖ ≤ 1 / 6 ^ L) (a : ℕ) :
    ‖coeff (twisted F s δ) s a - coeff (trunc F L) s a‖ ≤ 3 * M / 6^L := by
  have hh : ∀ z ∈ sphere s 1, ‖(twisted F s δ - trunc F L) z‖ ≤ 3 * M / 6^L := by
    intro z hz
    have hz' := in_disk hs hz
    have hb := trunc_bound hf hR hM h hz' L
    have hc := h z (by linarith [norm_nonneg z])
    have hn : ‖δ*(z-s)‖ = ‖δ‖ := by rw [norm_mul, ← dist_eq_norm, mem_sphere.mp hz,mul_one]
    have hd' : ‖δ*(z-s)‖ ≤ 1 := by
      rw [hn]
      have hv : 1 / (6:ℝ)^L ≤ 1 :=
        one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
      linarith
    have he := (Complex.norm_exp_sub_one_le hd')
    rw [hn] at he
    have hz'' : ‖twisted F s δ z - F z‖ ≤ M * (1 / 6^L) := by
      rw [twisted, ← mul_sub_one,norm_mul]
      exact mul_le_mul hc (he.trans hd) (norm_nonneg _) hM
    rw [Pi.sub_apply]
    have ht := norm_sub_le_norm_sub_add_norm_sub (twisted F s δ z) (F z) (trunc F L z)
    rw [norm_sub_rev (F z)] at ht
    refine ht.trans ((add_le_add hz'' hb).trans (le_of_eq ?_))
    ring
  have hu := cauchy ((twist_diff hf s δ).sub (trunc_diff F L)) zero_lt_one a hh
  rw [coeff,iteratedDeriv_sub (twist_diff hf s δ).contDiff.contDiffAt
    (trunc_diff F L).contDiff.contDiffAt,sub_div,one_pow,div_one] at hu
  exact hu

-- The `a`-th Taylor coefficient of `z ↦ z ^ n` at `s`.
private def scalar (s : ℂ) (a n : ℕ) := coeff (fun z => z^n) s a

private lemma coeff_term (F : ℂ → ℂ) (s : ℂ) (a n : ℕ) :
    coeff (term F n) s a = scalar s a n * coeff F 0 n := by
  unfold term scalar coeff
  rw [iteratedDeriv_const_mul_field];ring

private lemma coeff_trunc (F : ℂ → ℂ) (s : ℂ) (a L : ℕ) :
    coeff (trunc F L) s a = ∑ n ∈ range L, scalar s a n * coeff F 0 n := by
  rw [coeff,trunc,iteratedDeriv_sum (fun i _ => (term_diff F i).contDiff.contDiffAt),sum_div]
  exact sum_congr rfl fun n _ => coeff_term _ _ _ _

private lemma term_est (hf : Differentiable ℂ F) (hR : 0 < R) (hM : 0 ≤ M)
    (h : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M) (hs : 6 * (‖s‖ + 1) ≤ R) (a n : ℕ) :
    ‖scalar s a n * coeff F 0 n‖ ≤ M / 6^n := by
  rw [← coeff_term]
  have hu := cauchy (s := s) (term_diff F n) zero_lt_one a
    (fun z hz => terms hf hR hM h (in_disk hs hz) n)
  simpa [div_pow,div_eq_mul_inv] using hu

private lemma poly_deriv (p : Polynomial ℂ) (s : ℂ) (a : ℕ) :
    iteratedDeriv a (fun z => p.eval z) s = a.factorial * (p.taylor s).coeff a := by
  have he : iteratedDeriv a (fun z => p.eval z) s = ((Polynomial.derivative^[a]) p).eval s := by
    induction a generalizing p with
    | zero => simp
    | succ a ih =>
      rw [iteratedDeriv_succ', Function.iterate_succ_apply,
        show deriv (fun z => p.eval z) = (fun z => (Polynomial.derivative p).eval z) from
          funext (fun _ => p.deriv),ih]
  rw [he,← Polynomial.factorial_smul_hasseDeriv,Polynomial.taylor_coeff]
  simp [nsmul_eq_mul]

/-- The Taylor coefficients of a polynomial function are those of `Polynomial.taylor`. -/
public lemma coeff_poly (p : Polynomial ℂ) (s : ℂ) (a : ℕ) :
    coeff (fun z => p.eval z) s a = (p.taylor s).coeff a := by
  rw [coeff,poly_deriv,mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- The `a`-th Taylor coefficient at `s` of `p z * exp (w z) * exp ((w' - w) (z - s))`, computed. -/
public lemma twisted_poly (p : Polynomial ℂ) (w w' s : ℂ) (a : ℕ) :
    coeff (twisted (fun z => p.eval z * Complex.exp (w*z)) s (w'-w)) s a =
      ∑ i ∈ range (a+1),
        (p.taylor s).coeff i * ((w')^(a-i) / (a-i).factorial) * Complex.exp (w*s) := by
  have he : twisted (fun z => p.eval z * Complex.exp (w*z)) s (w'-w) =
      fun z => Complex.exp ((w-w')*s) *
        ((fun z => p.eval z) * (fun z => Complex.exp (w'*z))) z := by
    funext z
    rw [twisted, Pi.mul_apply, mul_assoc,← Complex.exp_add, mul_left_comm,← Complex.exp_add]
    ring_nf
  have hc : Differentiable ℂ (fun z => p.eval z) := fun z => (p.hasDerivAt z).differentiableAt
  have hw : Differentiable ℂ (fun z => Complex.exp (w'*z)) := by fun_prop
  rw [he,coeff,iteratedDeriv_const_mul_field,
    iteratedDeriv_mul hc.contDiff.contDiffAt hw.contDiff.contDiffAt,
    mul_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have hia : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have hf : (a.choose i : ℂ)*i.factorial*(a-i).factorial = a.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hia
  have nf : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ng : ((a-i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [poly_deriv,iteratedDeriv_cexp_const_mul,show w*s = (w-w')*s + w'*s by ring,Complex.exp_add]
  field_simp
  linear_combination (p.taylor s).coeff i * w'^(a-i) * hf

/-- The pieces of `sum_piece`: Taylor coefficients of `F` at `0`, then a remainder. -/
@[expose] public def piece (F : ℂ → ℂ) (s δ : ℂ) (a L : ℕ) (n : Fin (L + 1)) : ℂ :=
  if n.val < L then coeff F 0 n else coeff (twisted F s δ) s a - coeff (trunc F L) s a

/-- The weights of `sum_piece`. -/
public def weight (s : ℂ) (a L : ℕ) (n : Fin (L + 1)) : ℂ :=
  if n.val < L then scalar s a n else 1

/-- The Taylor coefficient of `twisted F s δ` at `s` is the weighted sum of its pieces. -/
public lemma sum_piece (F : ℂ → ℂ) (s δ : ℂ) (a L : ℕ) :
    coeff (twisted F s δ) s a = ∑ n, weight s a L n * piece F s δ a L n := by
  rw [Fin.sum_univ_castSucc]
  simp only [weight,piece,Fin.val_castSucc,Fin.isLt,ite_true,Fin.val_last,lt_self_iff_false,
    ite_false,one_mul,coeff_trunc,← Fin.sum_univ_eq_sum_range]
  abel

/-- Under the stated hypotheses, the `n`-th weighted piece is at most `3 M / 6 ^ n`. -/
public lemma piece_est (hf : Differentiable ℂ F) (hR : 0 < R) (hM : 0 ≤ M)
    (h : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M) (hs : 6 * (‖s‖ + 1) ≤ R)
    (hd : 2 * ‖δ‖ ≤ 1 / 6 ^ L) (a : ℕ) (n : Fin (L + 1)) :
    ‖weight s a L n * piece F s δ a L n‖ ≤ 3*M / 6^n.val := by
  unfold weight piece
  by_cases hn : n.val < L
  · rw [ite_eq_left hn,ite_eq_left hn]
    exact (term_est hf hR hM h hs a n.val).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · rw [ite_eq_right hn,ite_eq_right hn,one_mul,show n.val = L by omega]
    exact err hf hR hM h hs hd a

end MatveevTwoLogsComplex.Internal.Taylor

end

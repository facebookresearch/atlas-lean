/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.Polynomial.Taylor
public import MathlibExt.Combinatorics.CanonicalLineModelRootAsymptotic
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.Lemma

/-!
# Binomial polynomials

The polynomials `B n = X (X - 1) ⋯ (X - n + 1) / n!`, which take integer values at integers, and the
products `column h j = B h ^ (j / h) * B (j % h)`: for `h > 0`, the denominators of the column
polynomials' Taylor coefficients at integers divide powers of `lcm(1, …, h)`, the span of the first
`N` of them, shifted, contains every polynomial of degree less than `N`, and they are bounded on
disks.
-/

noncomputable section
namespace MatveevTwoLogsComplex.Internal.Newton
open Polynomial

/-- The binomial polynomial `X (X - 1) ⋯ (X - n + 1) / n!`, as `complexBinomialPolynomial 0 n`. -/
public abbrev B (n : ℕ) : Polynomial ℂ := MetaMathlibExt.complexBinomialPolynomial 0 n

/-- `B 0 = 1`. -/
public lemma B_zero : B 0 = 1 := by
  simp [B, MetaMathlibExt.complexBinomialPolynomial]

private lemma B_succ (n : ℕ) : B (n+1) = C ((n+1:ℂ)⁻¹) * (X - C (n:ℂ)) * B n := by
  simp [B, MetaMathlibExt.complexBinomialPolynomial, Finset.prod_range_succ, Nat.factorial_succ,
    smul_eq_C_mul]
  ring

/-- `(n + 1) B (n + 1) = (X - n) B n`, composed with a polynomial `p`. -/
public lemma step (n : ℕ) (p : Polynomial ℂ) :
    C (n+1:ℂ) * (B (n+1)).comp p = (p-C (n:ℂ)) * (B n).comp p := by
  have h : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [B_succ,mul_comp,mul_comp,C_comp,sub_comp,X_comp,C_comp,← mul_assoc,← mul_assoc,
    ← map_mul,mul_inv_cancel₀ h,map_one,one_mul]

private lemma pascal (n : ℕ) (p : Polynomial ℂ) :
    (B (n+1)).comp (p + 1) = (B (n+1)).comp p + (B n).comp p := by
  induction n with
  | zero => rw [B_succ, B_zero]; simp
  | succ n ih =>
    have hz : (n+1+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
    apply mul_left_cancel₀ (show C (↑(n+1:ℕ)+1:ℂ) ≠ 0 by
      apply C_ne_zero.mpr; simpa only [Nat.cast_succ] using hz)
    rw [mul_add,step,step,ih]
    simp only [Nat.cast_succ,map_add,map_one]
    have h := step n p
    rw [map_add,map_one] at h
    linear_combination -h

private lemma deg (n : ℕ) : (B n).degree = n := by
  induction n with
  | zero => simp [B_zero]
  | succ n ih =>
    have hz : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [B_succ,degree_mul,degree_mul,degree_C (inv_ne_zero hz),degree_X_sub_C,ih]
    simp [add_comm]

private lemma nonzero (n : ℕ) : B n ≠ 0 := degree_ne_bot.mp (by simp [deg])

private def ints : Subring (Polynomial ℂ) := (mapRingHom (Int.castRingHom ℂ)).range
private lemma ints_X : (X : Polynomial ℂ) ∈ ints := ⟨X,by simp⟩
private lemma ints_C (n : ℕ) : C (n:ℂ) ∈ ints := ⟨C (n:ℤ), by simp⟩
private lemma int_coeff (p : Polynomial ℂ) (hp : p ∈ ints) (j : ℕ) :
    ∃ z : ℤ, (z : ℂ) = p.coeff j := by
  obtain ⟨q,rfl⟩ := hp
  exact ⟨q.coeff j,by simp⟩

private lemma divides (h i : ℕ) (hi : 1 ≤ i) (hh : i ≤ h) : i ∣ Nat.lcmUpto h :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hi,hh⟩)

private lemma base_aux (M n : ℕ) (hM : ∀ i : ℕ, 1 ≤ i → i ≤ n → i ∣ M) :
    ∃ q ∈ ints, C (n+1:ℂ) * (B (n+1)).comp (C (M:ℂ) * X) = C (M:ℂ) * X * q := by
  induction n with
  | zero => exact ⟨1,ints.one_mem,by rw [B_succ, B_zero]; simp⟩
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := ih (fun i hi hi' => hM i hi (by omega))
    obtain ⟨r,hr⟩ := hM (n+1) (by omega) le_rfl
    have h : C (M:ℂ) = C (n+1:ℂ) * C (r:ℂ) := by rw [hr];simp
    refine ⟨q * (C (r:ℂ) * X - 1),ints.mul_mem hq (ints.sub_mem
      (ints.mul_mem (ints_C _) ints_X) ints.one_mem),?_⟩
    rw [step,← mul_assoc,← he,Nat.cast_succ]
    conv_lhs => lhs; lhs; lhs; rw [h]
    ring

private lemma base_int (M n : ℕ) (hM : ∀ i : ℕ, 1 ≤ i → i ≤ n → i ∣ M) :
    (B n).comp (C (M:ℂ) * X) ∈ ints := by
  cases n with
  | zero => simp [B_zero]
  | succ n =>
    obtain ⟨q,hq,he⟩ := base_aux M n (fun i hi hi' => hM i hi (by omega))
    obtain ⟨r,hr⟩ := hM (n+1) (by omega) le_rfl
    have h : C (M:ℂ) = C (n+1:ℂ) * C (r:ℂ) := by rw [hr];simp
    have h0 : C (n+1:ℂ) ≠ 0 := by
      exact C_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
    have he' : (B (n+1)).comp (C (M:ℂ) * X) = C (r:ℂ) * X * q := by
      apply mul_left_cancel₀ h0
      rw [he,h]; ring
    rw [he']; exact ints.mul_mem (ints.mul_mem (ints_C _) ints_X) hq

private lemma integer (s : ℤ) (M n : ℕ) (hM : ∀ i : ℕ, 1 ≤ i → i ≤ n → i ∣ M) :
    (B n).comp (C (M:ℂ) * X + C (s:ℂ)) ∈ ints := by
  induction n generalizing s with
  | zero => simp [B_zero]
  | succ n ih =>
    have prev (z : ℤ) := ih z (fun i hi hi' => hM i hi (by omega))
    have p (z : ℤ) : (B (n+1)).comp (C (M:ℂ)*X + C ((z+1:ℤ):ℂ)) =
        (B (n+1)).comp (C (M:ℂ)*X + C (z:ℂ)) + (B n).comp (C (M:ℂ)*X + C (z:ℂ)) := by
      rw [Int.cast_add,Int.cast_one,map_add,map_one,← add_assoc,pascal]
    induction s using Int.induction_on with
    | zero => simpa using base_int M (n+1) hM
    | succ z h => rw [p]; exact ints.add_mem h (prev _)
    | pred z h =>
      have h0 := p (-↑z-1)
      rw [sub_add_cancel] at h0
      rw [eq_sub_of_add_eq h0.symm]; exact ints.sub_mem h (prev _)

/-- The column polynomial `B h ^ (j / h) * B (j % h)`. -/
@[expose] public def column (h j : ℕ) := (B h) ^ (j / h) * B (j % h)

/-- For `0 < h` and `s : ℤ`, `lcm(1, …, h) ^ a ⋅ ((column h j).taylor s).coeff a` is an integer. -/
public lemma col_integral (h j : ℕ) (hh : 0 < h) (s : ℤ) (a : ℕ) :
    ∃ n : ℤ, (n:ℂ) = (Nat.lcmUpto h : ℂ)^a * ((column h j).taylor (s:ℂ)).coeff a := by
  let M := Nat.lcmUpto h
  have hI : (column h j).comp (C (M:ℂ) * X + C (s:ℂ)) ∈ ints := by
    rw [column,mul_comp,pow_comp]
    exact ints.mul_mem (ints.pow_mem (integer s M h (divides h)) _) (integer s M _
      (fun i hi hu => divides h i hi (hu.trans (Nat.mod_lt j hh).le)))
  obtain ⟨z,hz⟩ := int_coeff _ hI a
  refine ⟨z,?_⟩
  rw [mul_comm,← comp_C_mul_X_coeff,taylor_apply,comp_assoc,add_comp,X_comp,C_comp]
  exact hz

private lemma column_degree (h j : ℕ) : (column h j).degree = j := by
  rw [column,degree_mul,degree_pow,deg,deg]
  rw [nsmul_eq_mul]
  exact_mod_cast (show j/h*h+j%h=j by rw [Nat.mul_comm,Nat.div_add_mod])

/-- For `a < N`, `X ^ a` is in the span of the first `N` column polynomials shifted by `l`. -/
public lemma span {h N : ℕ} (l : ℂ) (a : ℕ) (ha : a < N) :
    X^a ∈ Submodule.span ℂ (Set.range (fun j : Fin N => (column h j).taylor l)) := by
  let q : Polynomial.Sequence ℂ := ⟨fun j => (column h j).taylor l,by simp [column_degree]⟩
  have he : Set.range (fun j : Fin N => (column h j).taylor l) = q '' Set.Iio N := by
    ext p; constructor
    · rintro ⟨j,rfl⟩; exact ⟨j,j.isLt,rfl⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨⟨j,hj⟩,rfl⟩
  rw [he, q.span_degreeLT
      (fun j _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (q.ne_zero j))),
    mem_degreeLT,degree_X_pow]
  exact_mod_cast ha

/-- `B n` takes integer values at integers. -/
public lemma int_value (s : ℤ) (n : ℕ) : ∃ z : ℤ, (z:ℂ) = (B n).eval (s:ℂ) := by
  obtain ⟨z,hz⟩ := int_coeff _ (integer s 0 n (fun _ _ _ => dvd_zero _)) 0
  rw [Nat.cast_zero,C_0,zero_mul,zero_add,comp_C,coeff_C_zero] at hz
  exact ⟨z,hz⟩

open Real

private lemma eval_rec (z : ℂ) (n : ℕ) :
    (↑n.factorial : ℝ) * ‖(B n).eval z‖ ≤ (‖z‖ + n) ^ n := by
  induction n with
  | zero => simp [B_zero]
  | succ n ih =>
    have h := congrArg (Polynomial.eval z) (step n X)
    simp only [comp_X,eval_mul,eval_C] at h
    have he := congrArg norm h
    rw [norm_mul, norm_mul, show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
      simpa only [Nat.cast_succ] using Complex.norm_natCast (n+1)] at he
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm ((n:ℝ)+1),mul_assoc,he,
      mul_left_comm, pow_succ']
    refine mul_le_mul ?_ (ih.trans ?_) (by positivity) (by positivity)
    · rw [eval_sub,eval_X,eval_C]
      refine (norm_sub_le z (n:ℂ)).trans ?_; rw [Complex.norm_natCast]; linarith
    · gcongr; linarith

/-- If `A, R ≥ 0` and `‖z‖ + n ≤ A R`, then `‖B n z‖ ≤ A ^ n exp R`. -/
public lemma eval_bound {A R : ℝ} {z : ℂ} {n : ℕ} (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hz : ‖z‖ + n ≤ A * R) : ‖(B n).eval z‖ ≤ A ^ n * exp R := by
  have h := (eval_rec z n).trans (pow_le_pow_left₀ (by positivity) hz n)
  rw [mul_pow] at h
  have h1 := Real.pow_div_factorial_le_exp R hr n
  have hn : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hn] at h1
  apply le_of_mul_le_mul_left _ hn
  exact h.trans ((mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ A^n)).trans
    (le_of_eq (by ring)))

private lemma col_bound {h j : ℕ} (hh : 0 < h) {z : ℂ} {D : ℝ} (hd : 1 ≤ D)
    (hz : ‖z‖ + h ≤ 294 * D * h) :
    ‖(column h j).eval z‖ ≤ exp ((j:ℝ) * log (294*D) + (j+h)) := by
  have he (n : ℕ) (hn : n ≤ h) := eval_bound (z := z) (n := n) (A := 294*D) (R := h)
    (by positivity) (by positivity) ((add_le_add_right (Nat.cast_le.mpr hn) _).trans hz)
  rw [column,eval_mul,eval_pow,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (he h le_rfl) (j/h))
    (he (j%h) (Nat.mod_lt _ hh).le) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add, Nat.div_add_mod,
    ← exp_nat_mul, ← exp_add, exp_add ((j:ℝ) * _),exp_nat_mul,exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    have hn : (↑(j/h) : ℝ) * h ≤ j := by exact_mod_cast Nat.div_mul_le_self j h
    linarith)) (by positivity)

/-- If `26 ≤ H ≤ h ≤ H + 1`, then `log lcm(1, …, h) ≤ 3.1 H`. -/
public lemma lcm_bound {h : ℕ} {H : ℝ} (hH : 26 ≤ H) (lo : H ≤ h) (hi : (h : ℝ) ≤ H + 1) :
    log (Nat.lcmUpto h) ≤ 3.1 * H := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  apply le_trans (Chebyshev.psi_le (by linarith))
  have h4 : log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have hp : (0:ℝ) < h := by linarith
  have hs := Real.sqrt_pos.mpr hp
  have ht := log_le_sub_one_of_pos (div_pos hs (exp_pos 1))
  rw [log_div hs.ne' (exp_pos _).ne',log_exp] at ht
  have hb : log (h:ℝ) ≤ 0.75 * √(h:ℝ) := by
    have hu : √(h:ℝ) / exp 1 ≤ 0.375 * √(h:ℝ) := by
      rw [div_le_iff₀ (exp_pos _)]
      linarith only [mul_le_mul_of_nonneg_right exp_one_gt_d9.le hs.le,hs]
    rw [Real.log_sqrt hp.le] at ht; linarith
  linarith only [mul_le_mul_of_nonneg_right h4 hp.le,mul_le_mul_of_nonneg_left hb hs.le,
    Real.sq_sqrt hp.le,hi,hH]

private lemma log294 : log 294 ≤ 5.7 := by
  have h : (294:ℝ)^10 ≤ exp 57 := by
    rw [show (57:ℝ) = (57:ℕ) * 1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (294:ℝ)^10 ≤ 2.718^57)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have he := log_le_log (by norm_num : (0:ℝ) < 294^10) h
  rw [log_pow,log_exp] at he; push_cast at he;linarith

/-- The bound `exp (0.15 s t / D)` for `column h j` on a disk, under the stated size conditions. -/
public lemma column_cost {D L H s t : ℝ} {h j : ℕ} (hd : 1 ≤ D) (hl : L = 1 + log D)
    (hh : 26 ≤ H) (lo : H ≤ h) (hi : (h : ℝ) ≤ H + 1)
    (hs : 90 * D * H ≤ s) (ht : 100000000 * L ≤ t) (hj : j * L ≤ 2 * t * H)
    {z : ℂ} (hz : ‖z‖ + h ≤ 294 * D * h) : ‖(column h j).eval z‖ ≤ exp (0.15 * s * t / D) := by
  have h0 : 0 < (h:ℝ) := by linarith
  apply le_trans (col_bound (Nat.cast_pos.mp h0) hd hz)
  rw [exp_le_exp,log_mul (by norm_num) (by positivity)]
  have hL : 1 ≤ L := by linarith [log_nonneg hd]
  have h1 : log 294 + log D + 1 ≤ 6.7 * L := by linarith [log294]
  have h2 : (h:ℝ) ≤ 0.1 * t * H := by nlinarith
  have h3 : 13.5*t*H ≤ 0.15*s*t/D := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ t by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j),hj,h2,h3]

end MatveevTwoLogsComplex.Internal.Newton

end

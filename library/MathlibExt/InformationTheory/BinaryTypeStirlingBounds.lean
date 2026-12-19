/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Real.Pi.Bounds
public import MathlibExt.NumberTheory.BinomialProductAsymptoticsTendstoProdMultinomialDiv

namespace InformationTheory

open Real MetaMathlibExt

private lemma remLower (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (large : a ≠ 1 ∨ b ≠ 1) :
    -(1/9:ℝ) ≤ stirlingRemainder (a+b)-stirlingRemainder a-stirlingRemainder b := by
  have cut (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i≤j) (hbig : i≠1 ∨ j≠1) :
      stirlingRemainder i+stirlingRemainder j-stirlingRemainder (i+j)≤1/9 := by
    have big : 2≤j := by omega
    have pos : 0≤stirlingRemainder (i+j) :=
      (by positivity : (0:ℝ)≤1/(12*((i+j:ℕ):ℝ)+1)).trans (stirlingRemainder_bounds _ (by omega)).1
    have upper (k m : ℕ) (hm : 0 < m) (hk : m≤k) : stirlingRemainder k≤1/(12*(m:ℝ)) :=
      (stirlingRemainder_bounds k (by omega)).2.trans (one_div_le_one_div_of_le
        (by positivity) (by gcongr))
    by_cases t : 3≤j
    · have h := upper i 1 (by decide) hi; have g := upper j 3 (by decide) t
      norm_num at h g;linarith
    by_cases u : 2 ≤ i
    · have h := upper i 2 (by decide) u;have g := upper j 2 (by decide) big
      norm_num at h g;linarith
    have ei : i=1 := by omega
    have ej : j=2 := by omega
    subst i;subst j;have h := (stirlingRemainder_bounds 1 (by decide)).2
    have g := (stirlingRemainder_bounds 2 (by decide)).2
    have l := (stirlingRemainder_bounds 3 (by decide)).1;norm_num at h g l ⊢;linarith
  rcases le_total a b with h|h
  · linarith [cut a b ha hb h large]
  · have l := cut b a hb ha h large.symm;rw [Nat.add_comm b a] at l;linarith

/-- **Explicit entropy prefactors bound every interior binary type class.**
For positive counts $a,b$, let $n=a+b$, $p=a/n$ and $v=np(1-p)$. The number of binary words
with $a$ ones and $b$ zeros is $\binom{n}{a}$. It lies between $e^{nh(p)}/\sqrt{8v}$ and
$e^{nh(p)}/\sqrt{2\pi v}$, inclusive, where $h$ is binary entropy in nats.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.1(a), (I.1), p. 174, asks for both type-count bounds
at interior weights with these constants. The positive-count formulation is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_type_stirling_bounds (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let n := a+b
    let p := (a:ℝ)/n
    let v := (n:ℝ)*p*(1-p)
    let Z := exp (n * binEntropy p)
    Z/√(8*v) ≤ (n.choose a : ℝ) ∧ (n.choose a : ℝ) ≤ Z/√(2*π*v) := by
  intro n p v Z
  have ap : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have bp : 0<(b:ℝ) := Nat.cast_pos.mpr hb
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left ha b)
  have nform : (n:ℝ)=a+b := Nat.cast_add a b
  have q : 1-p=(b:ℝ)/n := by dsimp [p];field_simp;linarith
  have ve : v=(a:ℝ)*b/n := by dsimp only [v];rw [q];dsimp only [p];field_simp
  have vp : 0<v := ve ▸ div_pos (mul_pos ap bp) np
  have z : log Z=n*log n-a*log a-b*log b := by
    dsimp only [Z];rw [log_exp,binEntropy_eq_negMulLog_add_negMulLog_one_sub,q]
    dsimp only [p];simp only [negMulLog_def];rw [log_div ap.ne' np.ne',log_div bp.ne' np.ne']
    field_simp;rw [nform];ring
  let R := stirlingRemainder n-stirlingRemainder a-stirlingRemainder b
  have cp : (0:ℝ)<n.choose a := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
  have ib : n-a=b := Nat.add_sub_cancel_left a b
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  change n.choose a*a.factorial*(n-a).factorial=n.factorial at hfac
  rw [ib] at hfac
  have fac := congrArg (fun k : ℕ => log (k:ℝ)) hfac
  push_cast at fac
  rw [log_mul (mul_pos cp (by positivity)).ne' (by positivity),log_mul cp.ne' (by positivity),
    log_factorial_stirlingRemainder n (by omega),log_factorial_stirlingRemainder a ha,
    log_factorial_stirlingRemainder b hb] at fac
  have eq : (n.choose a:ℝ)=Z/√(2*π*v)*exp R := by
    have rz : 0<Z := exp_pos _
    have sv : 0<√(2*π*v) := sqrt_pos.mpr (mul_pos (by positivity) vp)
    apply log_injOn_pos cp (mul_pos (div_pos rz sv) (exp_pos R))
    rw [log_mul (div_pos rz sv).ne' (exp_ne_zero _),log_exp,log_div rz.ne' sv.ne',
      log_sqrt (by positivity),log_mul (by positivity) vp.ne',ve,
      log_div (mul_pos ap bp).ne' np.ne',log_mul ap.ne' bp.ne',z]
    rw [log_mul (by positivity : (2*π:ℝ)≠0) np.ne',log_mul (by positivity : (2*π:ℝ)≠0) ap.ne',
      log_mul (by positivity : (2*π:ℝ)≠0) bp.ne'] at fac
    dsimp only [R];linarith
  have neg : R≤0 := by
    have h := (stirlingRemainder_bounds n (by omega)).2
    have l := (stirlingRemainder_bounds a ha).1
    have g := (stirlingRemainder_bounds b hb).1
    have inv : 1/(12*(n:ℝ)) ≤ 1/(12*a+1) := one_div_le_one_div_of_le
      (by positivity) (by rw [nform];linarith [show (1:ℝ)≤b by exact_mod_cast hb])
    dsimp only [R];linarith [show 0<(1:ℝ)/(12*b+1) by positivity]
  refine ⟨?_,?_⟩
  · by_cases ex : a=1 ∧ b=1
    · obtain ⟨rfl,rfl⟩ := ex
      have he : binEntropy (1/2)=log 2 := by simpa only [one_div] using binEntropy_two_inv
      have hs : √(4:ℝ)=2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤4),sqrt_nonneg (4:ℝ)]
      norm_num [Z,v,p,n];rw [he,two_mul,exp_add,exp_log (by norm_num),hs];norm_num
    have low : -(1/9:ℝ)≤R := remLower a b ha hb (by tauto)
    have ez : 8/9 ≤ exp R := by linarith [add_one_le_exp R]
    have ratio : √(2*π*v)≤(8/9:ℝ)*√(8*v) := by
      have l := sq_sqrt (by positivity : 0≤2*π*v);have h := sq_sqrt (by positivity : 0≤8*v)
      nlinarith [mul_le_mul_of_nonneg_right pi_lt_d2.le vp.le,sqrt_nonneg (2*π*v),sqrt_nonneg (8*v)]
    rw [eq];have zm : 0<Z := exp_pos _
    apply (div_le_iff₀ (by positivity : 0<√(8*v))).mpr
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div];apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left
      (ratio.trans (mul_le_mul_of_nonneg_right ez (sqrt_nonneg _))) zm.le]
  · rw [eq];exact mul_le_of_le_one_right (by dsimp [Z];positivity) (exp_le_one_iff.mpr neg)

end InformationTheory

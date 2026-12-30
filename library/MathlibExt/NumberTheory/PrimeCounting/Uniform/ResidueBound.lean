/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.PositiveProduct
import MathlibExt.Analysis.Complex.TaylorRemainder

/-!
# Bounding a residue by Taylor expansion

If a meromorphic function with alternating derivatives has a zero close to a
simple pole, Taylor expansion after removing the pole bounds the residue below.
-/

open Complex Filter Metric Finset
open scoped Topology ComplexOrder
noncomputable section

namespace DirichletCharacter

private lemma taylor_error {G : ℂ → ℂ} (hg : Differentiable ℂ G) {w z : ℂ} {M : ℝ}
    (hm : 0 ≤ M) (hb : ∀ s ∈ sphere w (1 / 2), ‖G s‖ ≤ M)
    (hz : ‖z - w‖ ≤ 1 / 4) (n : ℕ) :
    ‖G z - ∑ k ∈ range (n + 1),
      iteratedDeriv k G w / k.factorial * (z - w) ^ k‖ ≤ M * (1 / 2 : ℝ) ^ n := by
  obtain ⟨g, _, ht, hc⟩ := exists_taylor_remainder_circleIntegral isOpen_univ
    (Set.mem_univ w) (hg.differentiableOn.analyticOnNhd isOpen_univ) (n + 1)
  have hz' : z ∈ ball w (1 / 2) := by rw [mem_ball, dist_eq]; linarith
  have hbound : ‖g z‖ ≤ 1 / 2 * (M / ((1 / 2 : ℝ) ^ (n + 1) * (1 / 4))) := by
    rw [hc _ (Set.subset_univ _) z hz', ← smul_eq_mul]
    apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num)
    intro s hs
    have hs' : ‖s - w‖ = 1 / 2 := by rwa [mem_sphere, dist_eq] at hs
    have hsz : 1 / 4 ≤ ‖s - z‖ := by
      have h := norm_sub_norm_le (s - w) (z - w)
      rw [sub_sub_sub_cancel_right] at h
      linarith
    rw [norm_div, norm_mul, norm_pow, hs']
    gcongr
    exact hb s hs
  rw [ht z (Set.mem_univ _), add_sub_cancel_left, norm_mul, norm_pow]
  refine (mul_le_mul hbound (pow_le_pow_left₀ (norm_nonneg _) hz (n+1))
    (by positivity) (by positivity)).trans_eq ?_
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (n+1), pow_mul,
    pow_succ (1 / 2 : ℝ) n]
  have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  field_simp

/-- Apply `iteratedDeriv_fun_mul` to a function locally equal to $(s-1)F(s)$ near $w$, where
$F$ is analytic, to compute the derivative of order $n+1$. -/
private lemma deriv_linear_mul {F G : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ F w)
    (he : G =ᶠ[𝓝 w] fun s ↦ (s - 1) * F s) (n : ℕ) :
    iteratedDeriv (n + 1) G w =
      (w - 1) * iteratedDeriv (n + 1) F w + (n + 1) * iteratedDeriv n F w := by
  rw [he.iteratedDeriv_eq, iteratedDeriv_fun_mul
    (f := fun s : ℂ ↦ s - 1) (by fun_prop) hf.contDiffAt]
  rw [sum_range_succ', sum_range_succ']
  have hz : ∀ i : ℕ, iteratedDeriv (i + 1 + 1) (fun s : ℂ ↦ s - 1) w = 0 := by
    intro i
    rw [iteratedDeriv_succ', show deriv (fun s : ℂ ↦ s - 1) = fun _ ↦ 1 by
      ext1 x; simp, iteratedDeriv_const, ite_eq_right (by omega)]
  simp [hz, Nat.choose_one_right, iteratedDeriv_one]
  ring

private def termAt (F : ℂ → ℂ) (w : ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  iteratedDeriv n F w / n.factorial * (- (r : ℂ)) ^ n

private lemma telescope {F G : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ F w)
    (he : G =ᶠ[𝓝 w] fun s ↦ (s - 1) * F s) (r : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), termAt G w r k =
      (w - 1) * termAt F w r n + (w - 1 - r) * ∑ k ∈ range n, termAt F w r k := by
  induction n with
  | zero => simp [termAt, he.eq_of_nhds]
  | succ n ih =>
    have hs : termAt G w r (n + 1) =
        (w - 1) * termAt F w r (n + 1) - r * termAt F w r n := by
      unfold termAt
      rw [deriv_linear_mul hf he n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
      ring
    rw [sum_range_succ, ih, hs, sum_range_succ]
    ring

private lemma one_le_sum_re {F : ℂ → ℂ} {w : ℂ} (hw : F w = 1)
    (ha : ∀ k, 0 ≤ (-1 : ℂ) ^ k * iteratedDeriv k F w) {r : ℝ} (hr : 0 ≤ r)
    {n : ℕ} (hn : 0 < n) : 1 ≤ (∑ k ∈ range n, termAt F w r k).re := by
  rw [re_sum]
  have hpos (k : ℕ) : 0 ≤ termAt F w r k := by
    unfold termAt
    rw [show -(r : ℂ) = -1 * r by ring, mul_pow]
    have hr' : 0 ≤ (r : ℂ) := zero_le_real.mpr hr
    convert mul_nonneg (div_nonneg (ha k) (Nat.cast_nonneg (α := ℂ) k.factorial))
      (pow_nonneg hr' k) using 1
    ring
  have h := single_le_sum (s := range n) (f := fun k ↦ (termAt F w r k).re)
    (fun k _ ↦ (Complex.nonneg_iff.mp (hpos k)).1) (mem_range.mpr hn)
  simpa [termAt, hw] using h

private lemma real_error {F G : ℂ → ℂ} {w : ℂ} {M : ℝ} (hg : Differentiable ℂ G)
    (hf : AnalyticAt ℂ F w) (he : G =ᶠ[𝓝 w] fun s ↦ (s - 1) * F s)
    (hm : 0 ≤ M) (hb : ∀ s ∈ sphere w (1 / 2), ‖G s‖ ≤ M)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) (n : ℕ) :
    |(G (w - r) - ((w - 1) * termAt F w r n +
      (w - 1 - r) * ∑ k ∈ range n, termAt F w r k)).re| ≤ M * (1 / 2 : ℝ) ^ n := by
  have h : ‖w - r - w‖ ≤ 1 / 4 := by
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, Complex.norm_of_nonneg hr]
    exact hr'
  rw [← telescope hf he r n]
  refine (abs_re_le_norm _).trans ?_
  simpa only [show w - (r : ℂ) - w = -r by ring, termAt] using taylor_error hg hm hb h n

/-- Suppose $G$ is entire and bounded by $M ≥ 0$ on the circle with center $9/8$ and radius
$1/2$. Near the center write $G(s)=(s-1)F(s)$ with $F$ analytic, $F(9/8)=1$, and all $(-1)^k
F^{(k)}(9/8)$ nonnegative real. If $G(1-d)=0$ for $0 < d ≤ 1/8$, then for every positive
integer $n$, $d ≤ (1+8d)^n (|G(1)| + M 2^{-n}) + M 2^{-n}$. -/
public theorem residue_bound_of_zero {F G : ℂ → ℂ} {M d : ℝ}
    (hg : Differentiable ℂ G) (hf : AnalyticAt ℂ F (9 / 8))
    (he : G =ᶠ[𝓝 (9 / 8 : ℂ)] fun s ↦ (s - 1) * F s)
    (hw : F (9 / 8) = 1) (ha : ∀ k, 0 ≤ (-1 : ℂ) ^ k * iteratedDeriv k F (9 / 8))
    (hm : 0 ≤ M) (hb : ∀ s ∈ sphere (9 / 8 : ℂ) (1 / 2), ‖G s‖ ≤ M)
    (hd : 0 < d) (hd' : d ≤ 1 / 8) (hz : G (1 - d) = 0) {n : ℕ} (hn : 0 < n) :
    d ≤ (1 + 8*d)^n * (‖G 1‖ + M * (1 / 2 : ℝ) ^ n) + M * (1 / 2 : ℝ) ^ n := by
  let w : ℂ := 9 / 8
  let r : ℝ := 1 / 8 + d
  have h₁ := real_error hg hf he hm hb (r := 1 / 8) (by norm_num) (by norm_num) n
  have h₂ := real_error hg hf he hm hb (r := r) (by unfold r; linarith) (by unfold r; linarith) n
  have hc : w - 1 - (↑(1 / 8 : ℝ) : ℂ) = 0 := by norm_num [w]
  rw [show (9 / 8 : ℂ) - ↑(1 / 8 : ℝ) = 1 by norm_num, hc, zero_mul, add_zero, sub_re] at h₁
  have hle : ((w - 1) * termAt F w (1 / 8) n).re ≤ ‖G 1‖ + M * (1 / 2 : ℝ) ^ n := by
    have h₃ := (le_abs_self _).trans (abs_re_le_norm (G 1))
    unfold w
    linarith [(abs_le.mp h₁).1]
  have hpow : (w - 1) * termAt F w r n =
      ↑((1 + 8*d)^n) * ((w - 1) * termAt F w (1 / 8) n) := by
    unfold termAt
    rw [show -(r : ℂ) = ↑(1 + 8*d) * (-↑(1 / 8 : ℝ) : ℂ) by unfold r; push_cast; ring,
      mul_pow, ofReal_pow]
    ring
  have hsum := one_le_sum_re hw ha (r := r) (by unfold r; linarith) hn
  have hr : (9 / 8 : ℂ) - 1 - r = -↑d := by unfold r; push_cast; ring
  rw [show (9 / 8 : ℂ) - r = 1 - ↑d by unfold r; push_cast; ring, hz, hr, hpow,
    zero_sub, neg_re, add_re, re_ofReal_mul, neg_mul, neg_re, re_ofReal_mul] at h₂
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (1 + 8*d)^n)
  unfold w at hmul
  linarith [(abs_le.mp h₂).2, mul_le_mul_of_nonneg_left hsum hd.le]

private lemma choose_degree {d M : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 16) (hm : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ q Y : ℝ, 1 ≤ q → 0 ≤ Y →
      (∀ n : ℕ, 0 < n → d ≤ (1 + 8*d)^n * (Y + M*q^2 * (1 / 2 : ℝ)^n) +
        M*q^2 * (1 / 2 : ℝ)^n) → c ≤ q ^ (64*d) * Y := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4)
    (by norm_num)).const_mul (2*M)
  rw [mul_zero] at ht
  obtain ⟨k, hk, hk'⟩ := ((ht.eventually (gt_mem_nhds (half_pos hd))).and
    (eventually_gt_atTop 0)).exists
  let A := (1 + 8*d)^k * Real.exp (8*d)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨d / 2 / A, by positivity, ?_⟩
  intro q Y hq hy hb
  have hq' : 0 < q := by linarith
  have hl := Real.log_nonneg hq
  let l := ⌈8 * Real.log q⌉₊
  have hl₁ : 8 * Real.log q ≤ l := Nat.le_ceil _
  have hl₂ : (l : ℝ) ≤ 8 * Real.log q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htail : (3/4 : ℝ)^l * q^2 ≤ 1 := by
    have hp : (3/4 : ℝ) ≤ Real.exp (-1/4) := by linarith [Real.add_one_le_exp (-1/4)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hp l)
      (sq_nonneg q)).trans ?_
    rw [← Real.exp_nat_mul, show q^2 = Real.exp (2 * Real.log q) by
          rw [two_mul, Real.exp_add, Real.exp_log hq', sq], ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  have hmain : (1+8*d)^(k+l) ≤ A * q^(64*d) := by
    rw [pow_add]
    unfold A
    rw [mul_assoc, Real.rpow_def_of_pos hq', ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (8*d)] :
      1 + 8*d ≤ Real.exp (8*d)) l).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hl₂ hd.le]
  have herror : (1+8*d)^(k+l) * (M*q^2 * (1/2 : ℝ)^(k+l)) ≤ M * (3/4)^k := by
    calc
      _ = M * (((1+8*d)*(1/2))^(k+l) * q^2) := by rw [mul_pow]; ring
      _ ≤ M * ((3/4)^(k+l) * q^2) := by gcongr; linarith
      _ ≤ _ := by
        rw [pow_add, mul_assoc ((3/4 : ℝ)^k)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) htail) hm.le
  have he' : M*q^2 * (1/2 : ℝ)^(k+l) ≤ M * (3/4)^k :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans herror
  rw [div_le_iff₀ hA]
  have hh := hb (k+l) (by omega)
  linarith [mul_le_mul_of_nonneg_right hmain hy]

/-- Fix $0<d ≤ 1/16$ and $M>0$. For real $q ≥ 1$, suppose $G$ is entire, $G(1-d)=0$, and
$|G(s)| ≤ Mq^2$ on $|s-9/8|=1/2$. Near $9/8$ let $G(s)=(s-1)F(s)$ with $F$ analytic,
$F(9/8)=1$, and $(-1)^k F^{(k)}(9/8)$ real and nonnegative for all integers $k ≥ 0$. Then
`residue_bound_of_zero` gives $|G(1)| ≥ c q^{-64d}$ for some $c>0$ depending only on $M,d$. -/
public theorem exists_le_residue_of_zero {d M : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 16)
    (hm : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℝ), 1 ≤ q → ∀ F G : ℂ → ℂ,
      Differentiable ℂ G → AnalyticAt ℂ F (9 / 8) →
      (G =ᶠ[𝓝 (9 / 8 : ℂ)] fun s ↦ (s - 1) * F s) → F (9 / 8) = 1 →
      (∀ k, 0 ≤ (-1 : ℂ) ^ k * iteratedDeriv k F (9 / 8)) →
      (∀ s ∈ sphere (9 / 8 : ℂ) (1 / 2), ‖G s‖ ≤ M*q^2) →
      G (1 - d) = 0 → c ≤ q ^ (64*d) * ‖G 1‖ := by
  obtain ⟨c, hc, h⟩ := choose_degree hd hd' hm
  refine ⟨c, hc, fun q hq F G hg hf he hw ha hb hz ↦
    h q _ hq (norm_nonneg _) fun n hn ↦ ?_⟩
  exact residue_bound_of_zero hg hf he hw ha (by positivity) hb hd (by linarith) hz hn

end DirichletCharacter

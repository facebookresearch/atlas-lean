/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FlatLittlewood.Defs
import MathlibExt.Analysis.FlatLittlewood.Cosine.Analytic
import MathlibExt.Analysis.FlatLittlewood.Cosine.Runs

/-!
# The cosine part of the flat Littlewood construction

We prove `exists_cosine_part`, a form of Theorem 2.3 with Lemma 3.3 of Balister, Bollobás, Morris,
Sahasrabudhe and Tiba in which the parameter $G$ is derived here, using the divided-difference
mean value theorem.

For an odd $t$ with $2^{t+G+13} \le n < 2^{t+G+15}$ and $T = 2^{t+10}$, the cosine polynomial is
$c(\theta) = \operatorname{Re}(z^T P_t(z) + z^{2T} Q_t(z))$ with $z = e^{2i\theta}$, supported on
$C = 2C'$, $C' = [T, T + 2^t) \cup [2T, 2T + 2^t)$; the other even frequencies carry the
Rudin–Shapiro sequence. We split $[0, \pi/2]$ into cells of length $\pi/n$; a cell is good if
$|c| \ge \lambda$ on it. Bad cells avoid both ends (Lemma 3.9) and occur in runs of at most six
(Lemma 3.4); the runs form the bad family, and each run carries two level crossings of
$c = \pm\lambda$, which a root count bounds.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Finset Real

/-- The block $C' = [T, T + 2^t) \cup [2T, 2T + 2^t)$. -/
private def blk (t : ℕ) : Finset ℕ :=
  Ico (rsShift t) (rsShift t + 2 ^ t) ∪ Ico (2 * rsShift t) (2 * rsShift t + 2 ^ t)

/-- Coefficients on the frequency $k' \le n$ (frequency $2k'$ of the final polynomial). -/
private def cc (t k : ℕ) : ℤ :=
  if k ∈ Ico (rsShift t) (rsShift t + 2 ^ t) then rsP t (k - rsShift t)
  else if k ∈ Ico (2 * rsShift t) (2 * rsShift t + 2 ^ t) then rsQ t (k - 2 * rsShift t)
  else rsSeq k

/-- The signs $e_k$. -/
private def sgn (t k : ℕ) : ℤ := cc t (k / 2)

/-- The cosine support $C = 2C'$. -/
private def cset (t : ℕ) : Finset ℕ := (blk t).image (2 * ·)

/-- The cosine polynomial. -/
private noncomputable def cpoly (t : ℕ) (θ : ℝ) : ℝ := ∑ k ∈ cset t, (sgn t k : ℝ) * cos (k * θ)

private theorem two_pow_le_rsShift (t : ℕ) : 2 ^ t ≤ rsShift t :=
  Nat.pow_le_pow_right two_pos (by omega)

private theorem cc_one {t j : ℕ} (hj : j < 2 ^ t) : cc t (rsShift t + j) = rsP t j := by
  unfold cc
  rw [ite_eq_left (Finset.mem_Ico.2 ⟨by omega, by omega⟩), Nat.add_sub_cancel_left]

private theorem cc_two {t j : ℕ} (hj : j < 2 ^ t) : cc t (2 * rsShift t + j) = rsQ t j := by
  have := two_pow_le_rsShift t
  unfold cc
  rw [ite_eq_right (by rw [Finset.mem_Ico]; omega),
    ite_eq_left (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
    Nat.add_sub_cancel_left]

private theorem cc_out {t k : ℕ} (hk : k ∉ blk t) : cc t k = rsSeq k := by
  unfold cc
  rw [blk, Finset.mem_union, not_or] at hk
  rw [ite_eq_right hk.1, ite_eq_right hk.2]

private theorem cc_pm (t k : ℕ) : cc t k = 1 ∨ cc t k = -1 := by
  unfold cc
  split_ifs with h1 h2
  · exact (rs_pm_one t _ (by rw [Finset.mem_Ico] at h1; omega)).1
  · exact (rs_pm_one t _ (by rw [Finset.mem_Ico] at h2; omega)).2
  · exact rsSeq_pm_one k

private theorem trigTerm_zero_re (c : ℤ) (ω x : ℝ) :
    (trigTerm (c : ℂ) ω 0 x).re = c * Real.cos (ω * x) := by
  unfold trigTerm
  rw [pow_zero, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_intCast, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

private theorem cpoly_eq_blk (t : ℕ) (θ : ℝ) :
    cpoly t θ = ∑ k ∈ blk t, (cc t k : ℝ) * cos (k * (2 * θ)) := by
  unfold cpoly cset
  rw [Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left two_pos h]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [sgn, Nat.mul_div_cancel_left k two_pos]
  push_cast
  ring_nf

private theorem blk_disjoint (t : ℕ) :
    Disjoint (Ico (rsShift t) (rsShift t + 2 ^ t)) (Ico (2 * rsShift t) (2 * rsShift t + 2 ^ t)) :=
  Finset.disjoint_left.2 fun k h1 h2 => by
    have := two_pow_le_rsShift t
    rw [Finset.mem_Ico] at h1 h2
    omega

/-- $c(\theta) = \sigma \operatorname{Re} H(2T\theta)$. -/
private theorem cpoly_eq_fRe (t : ℕ) (θ : ℝ) :
    cpoly t θ = rsNorm t * fRe t 0 (2 * rsShift t * θ) := by
  have hT : (rsShift t : ℝ) ≠ 0 := (rsShift_pos t).ne'
  have hσ : rsNorm t ≠ 0 := (rsNorm_pos t).ne'
  rw [cpoly_eq_blk, blk, Finset.sum_union (blk_disjoint t), Finset.sum_Ico_eq_sum_range,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, fRe, hFun,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum, ← mul_assoc,
    mul_inv_cancel₀ hσ, one_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [cc_one hj', cc_two hj', Complex.add_re, trigTerm_zero_re, trigTerm_zero_re]
  have e1 : ((rsShift t + j : ℕ) : ℝ) * (2 * θ) = (1 + j / rsShift t) * (2 * rsShift t * θ) := by
    push_cast; field_simp
  have e2 : ((2 * rsShift t + j : ℕ) : ℝ) * (2 * θ) =
      (2 + j / rsShift t) * (2 * rsShift t * θ) := by
    push_cast; field_simp
  rw [e1, e2]

/-- $|c(\theta)| \le 3\sigma$. -/
private theorem abs_cpoly_le (t : ℕ) (θ : ℝ) : |cpoly t θ| ≤ 3 * rsNorm t := by
  rw [cpoly_eq_fRe, abs_mul, abs_of_pos (rsNorm_pos t), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (rsNorm_pos t).le
  have := norm_hFun_le t 0 (2 * rsShift t * θ) (by norm_num)
  norm_num at this
  exact (Complex.abs_re_le_norm _).trans this

private theorem evenRange_eq (n : ℕ) : evenRange n = (Icc 1 n).image (2 * ·) := by
  ext k
  simp only [evenRange, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, r, rfl⟩
    exact ⟨r, ⟨by omega, by omega⟩, by ring⟩
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, r, by ring⟩

private theorem blk_subset {t n : ℕ} (hn : 2 * rsShift t + 2 ^ t ≤ n) : blk t ⊆ Icc 1 n := by
  intro k hk
  have := two_pow_le_rsShift t
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  rw [blk, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hk
  rw [Finset.mem_Icc]
  omega

private theorem im_term (r : ℤ) (k : ℕ) (φ : ℝ) :
    ((r : ℂ) * Complex.exp (φ * Complex.I) ^ k).im = r * Real.sin (k * φ) := by
  rw [← Complex.exp_nat_mul, show (k : ℂ) * (φ * Complex.I) = ((k * φ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, ← Complex.ofReal_intCast, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

/-- The even sine polynomial is at most $5\sqrt{n+1} + 2\sigma$. -/
private theorem abs_even_sine_le {t n : ℕ} (hn : 2 * rsShift t + 2 ^ t ≤ n) (θ : ℝ) :
    |∑ k ∈ evenRange n \ cset t, (sgn t k : ℝ) * sin (k * θ)| ≤
      5 * √((n + 1 : ℕ) : ℝ) + 2 * rsNorm t := by
  set z := Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) with hz
  have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hsub := blk_subset hn
  have e1 : ∑ k ∈ evenRange n \ cset t, (sgn t k : ℝ) * sin (k * θ) =
      ∑ k ∈ Icc 1 n \ blk t, (rsSeq k : ℝ) * sin (k * (2 * θ)) := by
    rw [evenRange_eq, cset,
      ← Finset.image_sdiff _ _ (fun a b h => Nat.eq_of_mul_eq_mul_left two_pos h),
      Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left two_pos h]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [sgn, Nat.mul_div_cancel_left k two_pos, cc_out (Finset.mem_sdiff.1 hk).2]
    push_cast
    ring_nf
  have e2 : ∑ k ∈ Icc 1 n, (rsSeq k : ℝ) * sin (k * (2 * θ)) =
      (∑ k ∈ range (n + 1), (rsSeq k : ℂ) * z ^ k).im := by
    rw [Complex.im_sum]
    simp_rw [hz, im_term]
    refine Finset.sum_subset (fun k hk => by
      rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega) fun k hk hk' => ?_
    have : k = 0 := by
      rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hk'; omega
    subst this
    simp
  have e3 : ∑ k ∈ blk t, (rsSeq k : ℝ) * sin (k * (2 * θ)) =
      (z ^ rsShift t * rsDP t 0 z + z ^ (2 * rsShift t) * rsDP t 0 z).im := by
    have h2T : 2 * rsShift t = 2 ^ (t + 11) := by rw [rsShift, pow_succ]; ring
    rw [blk, Finset.sum_union (blk_disjoint t), Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      rsDP_zero_eq, Finset.mul_sum, Finset.mul_sum, Complex.add_im, Complex.im_sum,
      Complex.im_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hb1 : rsSeq (rsShift t + j) = rsP t j := rsSeq_block_one (Finset.mem_range.1 hj)
      rw [hb1,
        show z ^ rsShift t * ((rsP t j : ℂ) * z ^ j) = (rsP t j : ℂ) * z ^ (rsShift t + j) by
          rw [pow_add]; ring, hz, im_term]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hb2 : rsSeq (2 * rsShift t + j) = rsP t j := by
        rw [h2T]; exact rsSeq_block_two (Finset.mem_range.1 hj)
      rw [hb2, show z ^ (2 * rsShift t) * ((rsP t j : ℂ) * z ^ j) =
          (rsP t j : ℂ) * z ^ (2 * rsShift t + j) by rw [pow_add]; ring, hz, im_term]
  rw [e1, Finset.sum_sdiff_eq_sub hsub, e2, e3]
  have hX := rsSeq_partial_le (n + 1) hz1
  have hP := norm_rsDP_le t hz1
  have hY : ‖z ^ rsShift t * rsDP t 0 z + z ^ (2 * rsShift t) * rsDP t 0 z‖ ≤ 2 * rsNorm t := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, hz1, one_pow, one_mul]
    have : ‖rsDP t 0 z‖ ≤ rsNorm t := hP
    linarith
  calc |(∑ k ∈ range (n + 1), (rsSeq k : ℂ) * z ^ k).im -
        (z ^ rsShift t * rsDP t 0 z + z ^ (2 * rsShift t) * rsDP t 0 z).im|
      ≤ |(∑ k ∈ range (n + 1), (rsSeq k : ℂ) * z ^ k).im| +
        |(z ^ rsShift t * rsDP t 0 z + z ^ (2 * rsShift t) * rsDP t 0 z).im| := abs_sub _ _
    _ ≤ ‖∑ k ∈ range (n + 1), (rsSeq k : ℂ) * z ^ k‖ +
        ‖z ^ rsShift t * rsDP t 0 z + z ^ (2 * rsShift t) * rsDP t 0 z‖ :=
        add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
    _ ≤ 5 * √((n + 1 : ℕ) : ℝ) + 2 * rsNorm t := add_le_add hX hY

/-- The scale: an odd $t$ with $2^{t+G+13} \le n < 2^{t+G+15}$. -/
private theorem exists_odd_scale {G n : ℕ} (hn : 2 ^ (G + 15) ≤ n) :
    ∃ t, Odd t ∧ 2 ^ (t + G + 13) ≤ n ∧ n < 2 ^ (t + G + 15) := by
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := G + 15); omega
  set m := Nat.log 2 n
  have hm1 : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
  have hm2 : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hm3 : G + 15 ≤ m := Nat.le_log_of_pow_le (by norm_num) hn
  rcases Nat.even_or_odd (m - G - 13) with ⟨r, hr⟩ | hodd
  · refine ⟨m - G - 14, ⟨r - 1, by omega⟩, ?_, ?_⟩
    · exact (Nat.pow_le_pow_right two_pos (by omega)).trans hm1
    · exact hm2.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  · refine ⟨m - G - 13, hodd, ?_, ?_⟩
    · exact (Nat.pow_le_pow_right two_pos (by omega)).trans hm1
    · exact hm2.trans_le (Nat.pow_le_pow_right two_pos (by omega))

/-- The construction for one $n$, given the scale $t$. -/
private theorem cosine_data {G n t : ℕ} (hG : 40 ≤ G)
    (ht : Odd t) (hlo : 2 ^ (t + G + 13) ≤ n) (hhi : n < 2 ^ (t + G + 15)) :
    ∃ (C : Finset ℕ) (e : ℕ → ℤ) (F : BadFamily n),
      C ⊆ evenRange n ∧
      (F.N : ℝ) ≤ (2 : ℝ)⁻¹ ^ G * n ∧
      (∀ k ∈ evenRange n, e k = 1 ∨ e k = -1) ∧
      (∀ θ : ℝ, |∑ k ∈ C, (e k : ℝ) * cos (k * θ)| ≤ √n) ∧
      (∀ θ : ℝ, |∑ k ∈ evenRange n \ C, (e k : ℝ) * sin (k * θ)| ≤ 6 * √n) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ π / 2 → ¬ F.Mem θ →
        (2 : ℝ)⁻¹ ^ (4 * G + 33) * √n ≤ |∑ k ∈ C, (e k : ℝ) * cos (k * θ)|) := by
  -- natural-number facts
  have hTt : rsShift t = 2 ^ t * 1024 := by rw [rsShift, pow_add]; norm_num
  have h2t : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hGpow : 2 ^ 40 ≤ 2 ^ G := Nat.pow_le_pow_right two_pos hG
  have hlo' : 2 ^ t * 2 ^ G * 8192 ≤ n := by
    rw [pow_add, pow_add] at hlo; norm_num at hlo; linarith
  have hhi' : n < 2 ^ t * 2 ^ G * 32768 := by
    rw [pow_add, pow_add] at hhi; norm_num at hhi; linarith
  have hblk_n : 2 * rsShift t + 2 ^ t ≤ n := by
    have := Nat.mul_le_mul_left (2 ^ t) (Nat.one_le_two_pow : 1 ≤ 2 ^ G)
    rw [hTt]; linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hlo'
  -- real-number facts
  set N : ℝ := (n : ℝ) with hNdef
  set A : ℝ := (2 : ℝ) ^ t with hAdef
  set g : ℝ := (2 : ℝ) ^ G with hgdef
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hg40 : (2 : ℝ) ^ 40 ≤ g := pow_le_pow_right₀ (by norm_num) hG
  have hg1 : 1 ≤ g := le_trans (by norm_num) hg40
  have hloR : A * g * 8192 ≤ N := by
    rw [hNdef, hAdef, hgdef]; exact_mod_cast hlo'
  have hhiR : N < A * g * 32768 := by
    rw [hNdef, hAdef, hgdef]; exact_mod_cast hhi'
  have hN0 : 0 < N := by rw [hNdef]; exact_mod_cast hn0
  have hAg : A ≤ A * g := le_mul_of_one_le_right (by positivity) hg1
  have hAg1 : 1 ≤ A * g := one_le_mul_of_one_le_of_one_le hA1 hg1
  have hTR : (rsShift t : ℝ) = A * 1024 := by rw [hTt]; push_cast; rfl
  set σ := rsNorm t with hσdef
  have hσ0 : 0 < σ := rsNorm_pos t
  have hσsq : σ ^ 2 = 2 * A := by rw [hσdef, rsNorm_sq, pow_succ]; ring
  set T : ℝ := (rsShift t : ℝ) with hTdef
  set η : ℝ := 2 * T * π / N with hηdef
  have hη0 : 0 < η := by rw [hηdef]; have := rsShift_pos t; positivity
  have hηN : η * N = 2 * T * π := by rw [hηdef]; field_simp
  have hηg : η ≤ 1 / g := by
    rw [le_div_iff₀ (by positivity)]
    have : η * N * g ≤ N := by
      rw [hηN, hTR]
      have := mul_le_mul_of_nonneg_left Real.pi_le_four (by positivity : (0 : ℝ) ≤ 2048 * A * g)
      linarith
    have h2 : η * g * N ≤ 1 * N := by linarith
    exact le_of_mul_le_mul_right h2 hN0
  have hgsmall : 1 / g ≤ 1 / 2 ^ 40 := one_div_le_one_div_of_le (by positivity) hg40
  have hηsmall : η < 1 / 2048 := by
    calc η ≤ 1 / 2 ^ 40 := hηg.trans hgsmall
      _ < 1 / 2048 := by norm_num
  have hη101 : 101 * η ≤ 1 / 8 := by
    have : η ≤ 1 / 2 ^ 40 := hηg.trans hgsmall
    have : (1 : ℝ) / 2 ^ 40 * 101 ≤ 1 / 8 := by norm_num
    linarith
  set ε : ℝ := η ^ 3 / 128 with hεdef
  have hε0 : 0 < ε := by positivity
  have hεhalf : ε ≤ 1 / 2 := by
    have : η ^ 3 ≤ 1 := pow_le_one₀ hη0.le (by linarith)
    rw [hεdef]; linarith
  set lam : ℝ := σ * ε with hlamdef
  -- the cosine polynomial and the cells
  have hcp : ∀ θ, |cpoly t θ| = σ * |fRe t 0 (2 * T * θ)| := fun θ => by
    rw [cpoly_eq_fRe, abs_mul, abs_of_pos hσ0]
  have hcell : ∀ (j : ℕ) (θ : ℝ), j * π / N ≤ θ → θ ≤ (j + 1) * π / N →
      j * η ≤ 2 * T * θ ∧ 2 * T * θ ≤ (j + 1) * η := by
    intro j θ h1 h2
    have hT0 : 0 < 2 * T := by have := rsShift_pos t; positivity
    constructor
    · calc j * η = 2 * T * (j * π / N) := by rw [hηdef]; ring
        _ ≤ 2 * T * θ := by gcongr
    · calc 2 * T * θ ≤ 2 * T * ((j + 1) * π / N) := by gcongr
        _ = (j + 1) * η := by rw [hηdef]; ring
  let good : ℕ → Prop := fun j =>
    ∀ θ : ℝ, j * π / N ≤ θ → θ ≤ (j + 1) * π / N → lam ≤ |cpoly t θ|
  have good_of : ∀ j : ℕ, (∀ x, j * η ≤ x → x ≤ (j + 1) * η → ε ≤ |fRe t 0 x|) → good j := by
    intro j h θ h1 h2
    obtain ⟨hx1, hx2⟩ := hcell j θ h1 h2
    rw [hcp, hlamdef]
    exact mul_le_mul_of_nonneg_left (h _ hx1 hx2) hσ0.le
  let bad : ℕ → Prop := fun j => 2 * j ≤ n ∧ ¬ good j
  have hb1 : ∀ j, bad j → 100 ≤ j := by
    intro j ⟨_, hj⟩
    by_contra hlt
    push Not at hlt
    apply hj
    apply good_of
    intro x hx1 hx2
    have hj99 : (j : ℝ) + 1 ≤ 100 := by
      have h' : j + 1 ≤ 100 := by omega
      exact_mod_cast h'
    have hx0 : 0 ≤ x := le_trans (mul_nonneg (Nat.cast_nonneg j) hη0.le) hx1
    have hxs : |x| ≤ 1 / 8 := by
      rw [abs_of_nonneg hx0]
      have := mul_le_mul_of_nonneg_right hj99 hη0.le
      linarith
    have := fRe_ge_half_near_zero ht hxs
    rw [abs_of_pos (by linarith)]
    linarith
  have hb2 : ∀ j, bad j → 2 * j + 202 ≤ n := by
    intro j ⟨hjn, hj⟩
    by_contra hlt
    push Not at hlt
    apply hj
    apply good_of
    intro x hx1 hx2
    have hTpi : T * π = N / 2 * η := by rw [hηdef]; field_simp
    have hjR : (N : ℝ) ≤ 2 * j + 201 := by
      rw [hNdef]; exact_mod_cast (by omega : n ≤ 2 * j + 201)
    have hjR' : 2 * (j : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hjn
    have hxs : |x - rsShift t * π| ≤ 1 / 8 := by
      rw [← hTdef, hTpi, abs_le]
      have := mul_le_mul_of_nonneg_right hjR hη0.le
      have := mul_le_mul_of_nonneg_right hjR' hη0.le
      constructor <;> linarith
    have := fRe_ge_half_near_Tpi ht hxs
    rw [abs_of_pos (by linarith)]
    linarith
  have hb3 : ∀ j, ∃ i ≤ 6, ¬ bad (j + i) := by
    intro j
    obtain ⟨i, hi6, hi⟩ := exists_good_cell t hη0 hηsmall (j * η)
    refine ⟨i, hi6, fun hb => hb.2 (good_of (j + i) fun x hx1 hx2 => hi x ?_ ?_)⟩
    · push_cast at hx1; linarith
    · push_cast at hx2; linarith
  obtain ⟨F, hcover, hend⟩ := exists_badFamily n bad hb1 hb2 hb3
  -- membership: off the family, the cell of `θ` is good
  have hgood_cell : ∀ j : ℕ, 2 * j ≤ n → ¬ bad j → good j := fun j hj hb => by
    by_contra h; exact hb ⟨hj, h⟩
  refine ⟨cset t, sgn t, F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `C ⊆ evenRange n`
    intro k hk
    rw [cset, Finset.mem_image] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    rw [evenRange_eq]
    exact Finset.mem_image.2 ⟨k', blk_subset hblk_n hk', rfl⟩
  · -- the number of bad intervals
    set L' := 2 * rsShift t + 2 ^ t - 1 with hL'
    have hFN : F.N ≤ 2 * L' := by
      refine card_le_of_crossings (N := F.N) (cpoly t) (by unfold cpoly; fun_prop) lam 0 (π / 2)
        (fun i => F.a i * π / N) (fun i => F.b i * π / N) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro i j hij
        have := F.sep i j hij
        have h' : (F.b i : ℝ) < F.a j := by exact_mod_cast (by omega : F.b i < F.a j)
        gcongr
      · intro i; positivity
      · intro i
        have h := F.le_half i
        have h' : 2 * (F.b i : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast (by omega : 2 * F.b i ≤ n)
        rw [div_le_iff₀ hN0]
        have := mul_le_mul_of_nonneg_right h' Real.pi_pos.le
        linarith
      · intro i
        obtain ⟨hba, hpb, -⟩ := hend i
        have h100 := F.hundred_le i
        have h2a : 2 * (F.a i - 1) ≤ n := by have := F.le_half i; have := F.a_lt_b i; omega
        have hg := hgood_cell _ h2a hpb
        have hcast : ((F.a i - 1 : ℕ) : ℝ) + 1 = F.a i := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        refine hg _ ?_ ?_
        · rw [← hcast]; gcongr; linarith
        · rw [hcast]
      · intro i
        obtain ⟨-, -, hb⟩ := hend i
        have h2b : 2 * F.b i ≤ n := by have := F.le_half i; omega
        have hg := hgood_cell _ h2b hb
        refine hg _ le_rfl ?_
        gcongr; linarith
      · intro i
        obtain ⟨hba, -, -⟩ := hend i
        have h2a : 2 * F.a i ≤ n := by have := F.le_half i; have := F.a_lt_b i; omega
        have hng : ¬ good (F.a i) := fun hg => hba.2 hg
        simp only [good, not_forall, not_le] at hng
        obtain ⟨θ, h1, h2, h3⟩ := hng
        refine ⟨θ, h1, h2.trans ?_, h3⟩
        have : (F.a i : ℝ) + 1 ≤ F.b i := by exact_mod_cast F.a_lt_b i
        gcongr
      · intro s ℓ _ hs
        have hdbl : (s.image (fun θ => 2 * θ)).card = s.card :=
          Finset.card_image_of_injective _ fun a b h => by linarith [h]
        rw [← hdbl]
        have hT2 := two_pow_le_rsShift t
        refine card_level_le (blk t) (fun k => (cc t k : ℝ)) (m := L') (by omega) ?_ ?_ ?_ ℓ _ ?_
        · intro k hk
          rw [blk, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hk
          omega
        · rw [blk, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
          right; omega
        · have hL'eq : L' = 2 * rsShift t + (2 ^ t - 1) := by omega
          rw [hL'eq, cc_two (by omega)]
          rcases (rs_pm_one t (2 ^ t - 1) (by omega)).2 with h | h <;> rw [h] <;> norm_num
        · intro φ hφ
          obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hφ
          obtain ⟨h0, hπ, hval⟩ := hs θ hθ
          refine ⟨by linarith, by linarith, ?_⟩
          rw [← hval, cpoly_eq_blk]
    have hL'lt : 2 * L' * 2 ^ G ≤ n := by
      have : 2 * L' < 2 ^ t * 8192 := by rw [hL', hTt]; omega
      calc 2 * L' * 2 ^ G ≤ 2 ^ t * 8192 * 2 ^ G := Nat.mul_le_mul_right _ this.le
        _ = 2 ^ t * 2 ^ G * 8192 := by ring
        _ ≤ n := by linarith
    have hR : ((2 * L' : ℕ) : ℝ) * g ≤ N := by
      rw [hNdef, hgdef]; exact_mod_cast hL'lt
    have hFNR : (F.N : ℝ) ≤ ((2 * L' : ℕ) : ℝ) := by exact_mod_cast hFN
    rw [inv_pow, ← hgdef, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hFNR (by positivity : (0 : ℝ) ≤ g)
    linarith
  · -- signs
    intro k _
    exact cc_pm t (k / 2)
  · -- upper bound for the cosine polynomial
    intro θ
    have h := abs_cpoly_le t θ
    refine h.trans ?_
    rw [Real.le_sqrt (by positivity) hN0.le, mul_pow, hσsq]
    linarith
  · -- the even sine polynomial
    intro θ
    refine (abs_even_sine_le hblk_n θ).trans ?_
    have h1 : √((n + 1 : ℕ) : ℝ) ≤ 11 / 10 * √N := by
      rw [show (11 / 10 : ℝ) * √N = √((11 / 10) ^ 2 * N) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      push_cast
      have : (5 : ℝ) ≤ N := by linarith
      rw [← hNdef]
      linarith
    have h2 : 4 * σ ≤ √N := by
      rw [Real.le_sqrt (by positivity) hN0.le, mul_pow, hσsq]
      linarith
    linarith
  · -- the lower bound off the family
    intro θ hθ0 hθ hnot
    set j := ⌊θ * N / π⌋₊ with hj
    have hfl1 : (j : ℝ) ≤ θ * N / π := Nat.floor_le (by positivity)
    have hfl2 : θ * N / π < j + 1 := Nat.lt_floor_add_one _
    have hpi := Real.pi_pos
    have hc1 : j * π / N ≤ θ := by
      rw [div_le_iff₀ hN0]; rw [le_div_iff₀ hpi] at hfl1; linarith
    have hc2 : θ ≤ (j + 1) * π / N := by
      rw [le_div_iff₀ hN0]; rw [div_lt_iff₀ hpi] at hfl2; linarith
    have hjn : 2 * j ≤ n := by
      have : (j : ℝ) * π ≤ π / 2 * N := by
        rw [le_div_iff₀ hpi] at hfl1
        have := mul_le_mul_of_nonneg_right hθ hN0.le
        linarith
      have : 2 * (j : ℝ) ≤ N := le_of_mul_le_mul_right (by linarith) hpi
      rw [hNdef] at this
      exact_mod_cast this
    have hgj : good j := by
      refine hgood_cell j hjn fun hb => hnot ?_
      obtain ⟨i, hai, hbi⟩ := hcover j hb
      refine ⟨i, ?_, ?_⟩
      · have : (F.a i : ℝ) ≤ j := by exact_mod_cast hai
        calc (F.a i : ℝ) * π / n ≤ j * π / N := by gcongr
          _ ≤ θ := hc1
      · have : (j : ℝ) + 1 ≤ F.b i := by exact_mod_cast hbi
        calc θ ≤ (j + 1) * π / N := hc2
          _ ≤ F.b i * π / n := by gcongr
    have hlow := hgj θ hc1 hc2
    unfold cpoly at hlow
    refine le_trans ?_ hlow
    -- `δ √n ≤ λ`
    have hσlow : √N / (16384 * g) ≤ σ := by
      rw [div_le_iff₀ (by positivity)]
      have h : (√N) ^ 2 ≤ (σ * (16384 * g)) ^ 2 := by
        rw [Real.sq_sqrt hN0.le, mul_pow, hσsq]
        have := mul_le_mul_of_nonneg_left hg1 (by positivity : (0 : ℝ) ≤ A * g)
        linarith
      exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 h
    have hηlow : 1 / (16 * g) ≤ η := by
      rw [div_le_iff₀ (by positivity), hηdef, div_mul_eq_mul_div, le_div_iff₀ hN0, hTR]
      have := mul_le_mul_of_nonneg_left Real.two_le_pi (by positivity : (0 : ℝ) ≤ 32768 * A * g)
      linarith
    have hη3 : (1 / (16 * g)) ^ 3 ≤ η ^ 3 := pow_le_pow_left₀ (by positivity) hηlow 3
    have hδ : (2 : ℝ)⁻¹ ^ (4 * G + 33) = 1 / (g ^ 4 * 2 ^ 33) := by
      rw [inv_pow, pow_add, mul_comm 4 G, pow_mul, ← hgdef, one_div]
    rw [hδ, hlamdef, hεdef]
    calc 1 / (g ^ 4 * 2 ^ 33) * √N = √N / (16384 * g) * ((1 / (16 * g)) ^ 3 / 128) := by
          field_simp; ring
      _ ≤ σ * (η ^ 3 / 128) := by gcongr

/-- **Cosine part (a form of Balister et al., Theorem 2.3, with Lemma 3.3; the parameter $G$ is
derived here).** For every $G \ge 40$ there are $n_0$ and $\delta > 0$ such that for every
$n \ge n_0$ there are a set $C$ of even frequencies in $[1, 2n]$, signs $e_k = \pm 1$ on all even
$k \in [1, 2n]$ and a bad family (intervals $[a_i\pi/n, b_i\pi/n]$, $i < N$, with natural numbers
$100 \le a_i < b_i \le a_i + 6$, $2b_i + 200 \le n$ and $b_i + 1 \le a_j$ for $i < j$) of at most
$2^{-G} n$ intervals such that the cosine polynomial $c(\theta) = \sum_{k \in C} e_k \cos k\theta$
satisfies $|c| \le \sqrt n$ everywhere and $|c(\theta)| \ge \delta\sqrt n$ on $[0, \pi/2]$ off the
family, and the even sine polynomial $\sum_{k \notin C} e_k \sin k\theta$ over the other even
frequencies is at most $6\sqrt n$ in absolute value everywhere. -/
theorem exists_cosine_part (G : ℕ) (hG : 40 ≤ G) :
    ∃ n₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n ≥ n₀,
      ∃ (C : Finset ℕ) (e : ℕ → ℤ) (F : BadFamily n),
        C ⊆ evenRange n ∧
        (F.N : ℝ) ≤ (2 : ℝ)⁻¹ ^ G * n ∧
        (∀ k ∈ evenRange n, e k = 1 ∨ e k = -1) ∧
        (∀ θ : ℝ, |∑ k ∈ C, (e k : ℝ) * cos (k * θ)| ≤ √n) ∧
        (∀ θ : ℝ, |∑ k ∈ evenRange n \ C, (e k : ℝ) * sin (k * θ)| ≤ 6 * √n) ∧
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ π / 2 → ¬ F.Mem θ →
          δ * √n ≤ |∑ k ∈ C, (e k : ℝ) * cos (k * θ)|) := by
  refine ⟨2 ^ (G + 15), (2 : ℝ)⁻¹ ^ (4 * G + 33), by positivity, fun n hn => ?_⟩
  obtain ⟨t, ht, hlo, hhi⟩ := exists_odd_scale hn
  exact cosine_data hG ht hlo hhi

end MathlibExt.Analysis.FlatLittlewood

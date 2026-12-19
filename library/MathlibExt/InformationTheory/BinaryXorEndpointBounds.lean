/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.InformationTheory.Pinsker

/-!
# Binary XOR entropy at low and high entropy

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Lemma 16.5.10(3)–(4), p. 331, and §16.6.2, pp. 340–341.
The book proves endpoint inequalities for the binary entropy of the XOR of independent bits
under ordered-parameter and threshold hypotheses. Here the same constants are used on the
broader domains specified in the two theorems.
-/

namespace InformationTheory

open Real Set

private def mix (p q : ℝ) := p * (1 - q) + q * (1 - p)
private noncomputable def deficit (p : ℝ) := log 2 - binEntropy p

private lemma mix_mem {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    mix p q ∈ Icc (0 : ℝ) 1 := by
  refine ⟨add_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hq.2))
    (mul_nonneg hq.1 (sub_nonneg.mpr hp.2)), ?_⟩
  dsimp [mix]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2), mul_nonneg hp.1 hq.1]

private lemma weighted_log_two_mul (x : ℝ) : x * log (2 * x) = x * log 2 + x * log x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_mul two_ne_zero hx, mul_add]

-- Compare Bernoulli KL divergence from the fair bit with squared bias on both sides.
private lemma deficit_bounds {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (1 - 2 * p) ^ 2 ≤ 2 * deficit p ∧ deficit p ≤ (1 - 2 * p) ^ 2 := by
  have hD : deficit p = p * log (2 * p) + (1 - p) * log (2 * (1 - p)) := by
    simp only [deficit, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def,
      weighted_log_two_mul]
    ring
  have h := MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc hp.1 hp.2
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)
  rw [show p / (1 / 2) = 2 * p by ring,
    show (1 - p) / (1 - 1 / 2) = 2 * (1 - p) by ring, ← hD] at h
  have hterm (x : ℝ) (hx : 0 ≤ x) : x * log (2 * x) ≤ x * (2 * x - 1) := by
    rcases hx.eq_or_lt with rfl | hpos
    · simp
    · exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (mul_pos two_pos hpos)) hx
  refine ⟨by linarith only [h], ?_⟩
  rw [hD]
  linarith only [hterm p hp.1, hterm (1 - p) (sub_nonneg.mpr hp.2)]

/-- **High-entropy XOR deficit.** Let $h(x)=-x\log_2 x-(1-x)\log_2(1-x)$, with $0\log_2 0=0$,
be the binary entropy in bits, and call $1-h(x)$ the deficit of $x$. Let $p,q\in[0,1]$, let
$\tau$ be a real number with $1-h(p)\le\tau$, and let $s=p(1-q)+q(1-p)$, the probability that
the XOR of two independent bits with success probabilities $p$ and $q$ equals $1$. Then
$1-h(s)\le 20\tau(1-h(q))$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Lemma 16.5.10(4), p. 331, and §16.6.2, p. 341.
Part (4) gives this bound, with the same coefficient $20$, when $0\le p<q\le 1/2$,
$0<\tau<1/2$, $\tau\le 1-h(1/4)$, $h(p)\ge 1-\tau$ and $h(q)\ge 1-\tau$. The theorem here
assumes only $p,q\in[0,1]$ and $1-h(p)\le\tau$. -/
public theorem one_sub_binEntropy_xor_le {p q τ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hτ : 1 - binEntropy p / log 2 ≤ τ) :
    1 - binEntropy (p * (1 - q) + q * (1 - p)) / log 2 ≤ 20 * τ * (1 - binEntropy q / log 2) := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hlog₁ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb : 1 - 2 * mix p q = (1 - 2 * p) * (1 - 2 * q) := by unfold mix; ring
  have hs := (deficit_bounds (mix_mem hp hq)).2
  rw [hb, mul_pow] at hs
  have hqD : 0 ≤ deficit q := sub_nonneg.mpr binEntropy_le_log_two
  have hprod := hs.trans (mul_le_mul (deficit_bounds hp).1 (deficit_bounds hq).1
    (sq_nonneg _) (mul_nonneg two_pos.le (sub_nonneg.mpr binEntropy_le_log_two)))
  have hbits (x : ℝ) : 1 - binEntropy x / log 2 = deficit x / log 2 := by
    rw [deficit, sub_div, div_self hlog.ne']
  rw [hbits, div_le_iff₀ hlog] at hτ
  have ht : 0 ≤ τ :=
    nonneg_of_mul_nonneg_left ((sub_nonneg.mpr binEntropy_le_log_two).trans hτ) hlog
  rw [hbits, hbits, ← mul_div_assoc, div_le_div_iff_of_pos_right hlog]
  change deficit (mix p q) ≤ _
  have hpD : deficit p ≤ τ := hτ.trans (mul_le_of_le_one_right ht hlog₁)
  nlinarith only [hprod, mul_le_mul_of_nonneg_right hpD hqD, mul_nonneg ht hqD]

-- Nats bounds that retain the leading rare-event term and also hold at zero.
private lemma rare_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -(x * log x) ≤ binEntropy x ∧ binEntropy x ≤ -(x * log x) + x := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hlo := negMulLog_nonneg (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
  have hhi := negMulLog_le_one_sub_self (sub_nonneg.mpr hx.2)
  simp only [negMulLog_def] at hlo hhi ⊢
  constructor <;> linarith

private lemma weighted_log_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * log y ≤ x * log x + (y - x) := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [hxy]
  · have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hx'.trans_le hxy) hx')) hx
    simp only [log_div (hx'.trans_le hxy).ne' hx'.ne', mul_sub, mul_div_cancel₀ _ hx'.ne',
      mul_one] at h
    linarith

private lemma loss_le_four_mul {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Icc (0 : ℝ) (1 / 2)) :
    binEntropy p + binEntropy q - binEntropy (mix p q) ≤ 4 * (p + q) := by
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans (by norm_num)⟩
  have hs := mix_mem hp' hq'
  have hps : p ≤ mix p q := by
    dsimp [mix]; nlinarith [mul_nonneg hq.1 (show 0 ≤ 1 - 2 * p by linarith [hp.2])]
  have hqs : q ≤ mix p q := by
    dsimp [mix]; nlinarith [mul_nonneg hp.1 (show 0 ≤ 1 - 2 * q by linarith [hq.2])]
  have hls := log_nonpos hs.1 hs.2
  have hsmall : -(q * log (mix p q)) ≤ 1 := by
    linarith only [mul_le_mul_of_nonpos_right hqs hls, self_sub_one_le_mul_log hs.1, hs.1]
  have hbound := mul_le_mul_of_nonneg_left hsmall hp.1
  have h₁ := weighted_log_le hp.1 hps
  have h₂ := weighted_log_le hq.1 hqs
  have h₃ := (rare_bounds hs).1
  have h₄ := (rare_bounds hp').2
  have h₅ := (rare_bounds hq').2
  dsimp only [mix] at h₁ h₂ h₃ hbound ⊢
  nlinarith only [h₁, h₂, h₃, h₄, h₅, hbound, mul_nonneg hp.1 hq.1, hq.1]

private lemma rare_lower {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hxt : x ≤ t) :
    x * (-log t) ≤ binEntropy x := by
  rcases hx.1.eq_or_lt with hzero | hpos
  · simp [← hzero]
  · exact (mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hpos hxt)) hx.1).trans
      (by linarith only [(rare_bounds hx).1])

/-- **Near-additivity of low binary entropies under XOR.** Let
$h(x)=-x\log_2 x-(1-x)\log_2(1-x)$, with $0\log_2 0=0$, be the binary entropy in bits. Let
$p,q\in[0,1/2]$ and $0<\tau<1$ with $h(p)\le\tau$ and $h(q)\le\tau$, and let
$s=p(1-q)+q(1-p)$, the probability that the XOR of two independent bits with success
probabilities $p$ and $q$ equals $1$. Then $h(s)\ge(1-9/\log_2(1/\tau))(h(p)+h(q))$.

Source: For the entropy inequality, see V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Lemma 16.5.10(3), p. 331; §16.6.2, pp. 340–341.
Part (3) gives this bound, with the same constant $9$, under the further assumptions $p<q$ and
$\tau<1/2$, which the theorem here does not make. -/
public theorem binEntropy_xor_ge_near_sum {p q τ : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Icc (0 : ℝ) (1 / 2)) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hHp : binEntropy p / log 2 ≤ τ) (hHq : binEntropy q / log 2 ≤ τ) :
    (1 - 9 / logb 2 (1 / τ)) * (binEntropy p / log 2 + binEntropy q / log 2) ≤
      binEntropy (p * (1 - q) + q * (1 - p)) / log 2 := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have hl' : 1 / 2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  let L := -log τ
  have hL : 0 < L := neg_pos.mpr (log_neg hτ₀ hτ₁)
  have hsmall (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hh : binEntropy x / log 2 ≤ τ) :
      x * L ≤ binEntropy x := by
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
    have h := rare_lower hx' hx.2
    rw [one_div, log_inv, neg_neg] at h
    exact rare_lower hx' ((mul_le_mul_iff_left₀ hl).mp (h.trans ((div_le_iff₀ hl).mp hh)))
  let S := binEntropy p + binEntropy q
  have hSL : (p + q) * L ≤ S := by dsimp [S]; linarith only [hsmall p hp hHp, hsmall q hq hHq]
  have hfactor : 9 / logb 2 (1 / τ) = 9 * log 2 / L := by
    rw [logb, one_div, log_inv, div_div_eq_mul_div]
  have herror : S - binEntropy (mix p q) ≤ (9 * log 2 / L) * S := calc
    _ ≤ 4 * (p + q) := loss_le_four_mul hp hq
    _ ≤ (9 * log 2) * (p + q) := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hp.1 hq.1)
    _ = (9 * log 2 / L) * ((p + q) * L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hSL (by positivity)
  rw [← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hl, hfactor]
  change (1 - 9 * log 2 / L) * S ≤ binEntropy (mix p q)
  linarith only [herror]

end InformationTheory

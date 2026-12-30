/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumMeanPow
public import MathlibExt.NumberTheory.GcdSumMoments.High.PoleCoefficient
import MathlibExt.NumberTheory.GcdSumMoments.High.HalfIntegerCutoff
import MathlibExt.NumberTheory.GcdSumMoments.High.GoodHeight
import MathlibExt.NumberTheory.GcdSumMoments.High.WeightedMoment
import MathlibExt.NumberTheory.ShiftedZetaMoments.ZetaDisks
import MathlibExt.Analysis.Complex.RectangleIntegralMulInvSubSq
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Perron contour for powers of the mean gcd-sum function

For a natural number `k` with `2^k ≥ 16`, take `1/2 < b < 1` with `(1-b) 2^k = 24/7`.
Shifting the contour from `k + 2` to `b` gives a real polynomial `P` and a constant `A > 0`
independent of the cutoff. For all sufficiently large half-integers `w = N + 1/2` with
`N` natural, the moment through `N` differs from `w P(log w)` by at most
`A w^b (1 + log w)^(2^k + 72)`.
-/

namespace MetaMathlibExt

open Filter Real Polynomial RectilinearRectangle
open Complex (I)
open scoped Interval

private lemma norm_mean_pow_le (k n : ℕ) (hn : n ≠ 0) :
    ‖(↑(gcdSumMean n ^ k) : ℂ)‖ ≤ (n : ℝ) ^ k := by
  have hn' : 0 < (n : ℝ) := by positivity
  unfold gcdSumMean
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hn']
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 1 n, (n : ℝ) :=
      Finset.sum_le_sum fun j _ => by exact_mod_cast Nat.gcd_le_right j (Nat.pos_of_ne_zero hn)
    _ = _ := by simp [Nat.card_Icc]

private lemma regular_factor {g : ℕ → ℂ}
    (hg : ∀ s : ℂ, 1 / 2 < s.re → LSeriesSummable g s) (p : ℕ) :
    DifferentiableOn ℂ (fun s => riemannZeta₁ s ^ p * LSeries g s / s)
      {s : ℂ | 1 / 2 < s.re} := by
  have hd : DifferentiableOn ℂ (LSeries g) {s : ℂ | 1 / 2 < s.re} := by
    apply (LSeries_differentiableOn g).mono
    intro s hs
    obtain ⟨r, hr, hr'⟩ := exists_between (show 1 / 2 < s.re from hs)
    exact lt_of_le_of_lt (hg r (by simpa using hr)).abscissaOfAbsConv_le
      (EReal.coe_lt_coe_iff.mpr (by simpa using hr'))
  exact ((differentiable_riemannZeta₁.differentiableOn.pow p).mul hd).div differentiableOn_id
    fun s hs h => by norm_num [h] at hs

private lemma bounded_series {g : ℕ → ℂ} {b : ℝ} (hg : LSeriesSummable g b) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, b ≤ s.re → ‖LSeries g s‖ ≤ D := by
  refine ⟨(∑' n, ‖LSeries.term g b n‖) + 1, by positivity, fun s h => ?_⟩
  exact (MathlibExt.NumberTheory.ShiftedZetaMoments.norm_LSeries_le_of_re_le
    hg (z := s) (by simpa using h)).trans (le_add_of_nonneg_right zero_le_one)

private lemma rectangle_error {R L H J z : ℂ} {S : ℝ}
    (he : H - J + I * R - I * L = 2 * (π : ℂ) * I * z)
    {E : ℝ} (hr : ‖1 / (2 * (π : ℂ)) * R - (S : ℂ)‖ ≤ E) :
    |S - z.re| ≤ E + (‖L‖ + (‖H‖ + ‖J‖)) := by
  let a : ℂ := 1 / (2 * (π : ℂ))
  have ha : ‖a‖ ≤ 1 := by
    simp only [a, norm_div, norm_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    exact div_le_self zero_le_one (by linarith [Real.pi_gt_three])
  have hh : a * R - z = a * (L + I * (H - J)) := by
    have hz : a * (2 * (π : ℂ)) = 1 := by
      unfold a
      field_simp
    calc
      _ = a * (R + I * (2 * (π : ℂ) * I * z)) := by
        rw [show I * (2 * (π : ℂ) * I * z) = I ^ 2 * (2 * π) * z by ring,
          Complex.I_sq]
        linear_combination z * hz
      _ = _ := by
        rw [← he, show I * (H - J + I * R - I * L) =
          I * (H - J) + I ^ 2 * (R - L) by ring, Complex.I_sq]
        ring
  have he' : ‖a * R - z‖ ≤ ‖L‖ + (‖H‖ + ‖J‖) := by
    rw [hh, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
    exact add_le_add le_rfl (norm_sub_le _ _)
  have h := Complex.abs_re_le_norm ((S : ℂ) - z)
  rw [Complex.sub_re, Complex.ofReal_re] at h
  refine h.trans ?_
  rw [show (S : ℂ) - z = - (a * R - S) + (a * R - z) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  exact add_le_add hr he'

private noncomputable def powerIntegrand (w : ℝ) (p : ℕ) (g : ℕ → ℂ) (s : ℂ) :=
  ((w : ℂ) ^ s * (riemannZeta₁ s ^ p * LSeries g s / s)) / (s - 1) ^ p

private lemma powerIntegrand_eq (w : ℝ) (p : ℕ) (g : ℕ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    powerIntegrand w p g s = (w : ℂ) ^ s * (riemannZeta s ^ p * LSeries g s) / s := by
  rw [powerIntegrand, riemannZeta_eq_inv_sub_mul hs, mul_pow, inv_pow]
  ring

private lemma horizontal_bound {g : ℕ → ℂ} {b c w Y D : ℝ} {p : ℕ}
    (hw : 1 ≤ w) (hb : 1 / 2 < b) (hc : 1 < c) (hb' : b < 1) (hy : 1 ≤ Y)
    (hd : ∀ s : ℂ, b ≤ s.re → ‖LSeries g s‖ ≤ D)
    (hz : ∀ t : ℝ, |t| = Y → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      w ^ σ * ‖riemannZeta (σ + t * I)‖ ^ p ≤ ‖(σ : ℂ) + t * I‖)
    (t : ℝ) (ht : |t| = Y) :
    ‖∫ x in b..c, powerIntegrand w p g (x + t * I)‖ ≤ D * (c - b) := by
  have hbc := (hb'.trans hc).le
  rw [← abs_of_nonneg (sub_nonneg.mpr hbc)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hbc] at hx
  have hn (a : ℝ) : (x : ℂ) + t * I ≠ (a : ℂ) := by
    intro h
    have : t = 0 := by simpa using congrArg Complex.im h
    simp [this] at ht
    linarith
  have hne : (x : ℂ) + t * I ≠ 1 := by simpa using hn 1
  have hpos : 0 < ‖(x : ℂ) + t * I‖ := norm_pos_iff.mpr (by simpa using hn 0)
  rw [powerIntegrand_eq _ _ _ hne, norm_div, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hw), norm_mul, norm_pow,
    show ((x : ℂ) + t * I).re = x by simp, div_le_iff₀ hpos, ← mul_assoc, mul_comm D]
  exact mul_le_mul (hz t ht x (hb.le.trans hx.1.le) hx.2)
    (hd _ (by simpa using hx.1.le)) (norm_nonneg _) hpos.le

private lemma right_bound {w c Y : ℝ} {k N : ℕ} {g : ℕ → ℂ}
    (hg : ∀ s : ℂ, 1 < s.re → LSeries (fun n => ↑(gcdSumMean n ^ k)) s =
      riemannZeta s ^ (2 ^ k) * LSeries g s)
    (hw : 1 ≤ w) (hw' : w = N + 1 / 2) (hc : c = (k : ℝ) + 2) (hy : w ^ (k + 4) ≤ Y) :
    ‖1 / (2 * (π : ℂ)) * (∫ t in -Y..Y, powerIntegrand w (2 ^ k) g (c + t * I)) -
      (↑(∑ n ∈ Finset.Icc 1 N, gcdSumMean n ^ k) : ℂ)‖ ≤
        4 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  have hs (t : ℝ) : 1 < ((c : ℂ) + t * I).re := by
    rw [show ((c : ℂ) + t * I).re = c by simp, hc]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he (t : ℝ) : (c : ℂ) + t * I ≠ 1 := fun h => by simpa [h] using hs t
  simp_rw [powerIntegrand_eq _ _ _ (he _), ← hg _ (hs _), Complex.ofReal_sum]
  exact norm_perron_sub_sum_le (norm_mean_pow_le k) hw hw' hc hy

private lemma side_error {w c b Y D B E : ℝ} {k N n : ℕ} {g : ℕ → ℂ}
    (hn : 2 ^ k = n + 1) (hw : 1 ≤ w) (hb : 1 / 2 < b) (hb' : b < 1)
    (hc : 1 < c) (hy : 1 ≤ Y) (hg : ∀ s : ℂ, 1 / 2 < s.re → LSeriesSummable g s)
    (hr : ‖1 / (2 * (π : ℂ)) * (∫ t in -Y..Y, powerIntegrand w (2 ^ k) g (c + t * I)) -
      (↑(∑ j ∈ Finset.Icc 1 N, gcdSumMean j ^ k) : ℂ)‖ ≤ E)
    (hl : ‖∫ t in -Y..Y, powerIntegrand w (2 ^ k) g (b + t * I)‖ ≤ B)
    (hh : ∀ t : ℝ, |t| = Y → ‖∫ x in b..c, powerIntegrand w (2 ^ k) g (x + t * I)‖ ≤ D) :
    |(∑ j ∈ Finset.Icc 1 N, gcdSumMean j ^ k) -
      w * (perronPolynomial n (fun s => riemannZeta₁ s ^ (2 ^ k) * LSeries g s / s)).eval
        (log w)| ≤ E + (B + (D + D)) := by
  let H := fun s : ℂ => riemannZeta₁ s ^ (2 ^ k) * LSeries g s / s
  let Ω := {s : ℂ | 1 / 2 < s.re}
  have ho : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hH : DifferentiableOn ℂ H Ω := regular_factor hg _
  have hR : (ofBounds b c (-Y) Y).carrier ⊆ Ω := by
    intro z hz
    simp only [carrier, Complex.Rectangle, Complex.mem_reProdIm, ofBounds_first_re,
      ofBounds_second_re, Set.uIcc_of_le (hb'.trans hc).le] at hz
    exact hb.trans_le hz.1.1
  have hF : DifferentiableOn ℂ (fun s => (w : ℂ) ^ s * H s) Ω :=
    (differentiableOn_id.const_cpow (Or.inl
      (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hw).ne'))).mul hH
  let z := iteratedDeriv n (fun s => (w : ℂ) ^ s * H s) 1 / n.factorial
  have he : (ofBounds b c (-Y) Y).boundaryIntegral (powerIntegrand w (2 ^ k) g) =
      2 * (π : ℂ) * I * z := by
    have h := boundaryIntegral_ofBounds_div_sub_pow (c := 1) (by simpa using hb')
      (by simpa using hc) (by simp; linarith) (by simp; linarith) ho hR hF n
    unfold powerIntegrand
    rw [← hn] at h
    rw [h]
    unfold z
    ring
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_second_re, ofBounds_first_im,
    ofBounds_second_im, smul_eq_mul] at he
  have hmain : z.re = w * (perronPolynomial n H).eval (log w) :=
    re_iteratedDeriv_cpow_mul n (hH.analyticOnNhd ho 1 (by norm_num [Ω])) (zero_lt_one.trans_le hw)
  rw [← hmain]
  exact (rectangle_error he hr).trans (add_le_add le_rfl (add_le_add hl (add_le_add
    (hh (-Y) (by rw [abs_neg, abs_of_nonneg (by linarith)]))
    (hh Y (abs_of_nonneg (by linarith))))))

private lemma absorb_sides {Y w b E D B c : ℝ} {k q : ℕ}
    (hw : 1 ≤ w) (hb : 0 < b) (hbc : b < c) (hy : 1 ≤ Y) (hy' : Y ≤ 2 * w ^ (k + 4))
    (he : 0 ≤ E) (hd : 0 < D) (hB : 0 < B) :
    E + (w ^ b * D * (B * (1 + log Y) ^ q) + (D * (c - b) + D * (c - b))) ≤
      (E + (D * B * ((k : ℝ) + 4) ^ q + 2 * D * (c - b))) * w ^ b * (1 + log w) ^ q := by
  have hw₀ := zero_lt_one.trans_le hw
  have hlog : 1 + log Y ≤ ((k : ℝ) + 4) * (1 + log w) := by
    have h := log_le_log (zero_lt_one.trans_le hy) hy'
    rw [log_mul (by norm_num) (by positivity), log_pow] at h
    push_cast at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_nonneg (α := ℝ) k]
  have hpos := log_nonneg hw
  have hpos' := log_nonneg hy
  have hmul : 1 ≤ w ^ b * (1 + log w) ^ q :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow hw hb.le) (one_le_pow₀ (by linarith))
  rw [mul_assoc _ (w ^ b), add_mul, add_mul _ (2 * D * (c - b))]
  apply add_le_add (le_mul_of_one_le_right he hmul)
  apply add_le_add
  · apply le_trans (b := w ^ b * D * (B * (((k : ℝ) + 4) * (1 + log w)) ^ q))
    · gcongr
    rw [mul_pow]
    exact le_of_eq (by ring)
  · rw [← two_mul, ← mul_assoc]
    exact le_mul_of_one_le_right (by have := sub_pos.mpr hbc; positivity) hmul

/-- **Half-integer estimate for powers of the mean gcd-sum function.** For a natural $k$
with $2^k\ge16$ and $1/2<b<1$ satisfying $(1-b)2^k=24/7$, there exist a real polynomial
$P$ and a constant $A>0$ such that for all sufficiently large $w=N+1/2$ with $N$ natural,
the sum of the $k$-th powers of the mean gcd-sum function over $1\le n\le N$ differs from
$wP(\log w)$ by at most $Aw^b(1+\log w)^{2^k+72}$ in absolute value. -/
public theorem exists_gcdSumMean_pow_half_integer_bound (k : ℕ) (hp : 16 ≤ 2 ^ k)
    {b : ℝ} (hb : 1 / 2 < b) (hb' : b < 1) (hbp : (1 - b) * (2 : ℝ) ^ k = 24 / 7) :
    ∃ P : ℝ[X], ∃ A : ℝ, 0 < A ∧ ∀ᶠ w : ℝ in atTop, ∀ N : ℕ, w = N + 1 / 2 →
      |(∑ j ∈ Finset.Icc 1 N, gcdSumMean j ^ k) - w * P.eval (log w)| ≤
        A * w ^ b * (1 + log w) ^ (2 ^ k + 72) := by
  have hb₀ : 0 < b := by linarith
  obtain ⟨g, _, hg, _, hf⟩ := LSeries_gcdSumMean_pow_eq_riemannZeta_pow_mul k
  obtain ⟨D, hd, hD⟩ := bounded_series (b := b) (hg b (by simpa using hb))
  obtain ⟨B, hB, hleft⟩ := integral_le_of_norm_le_zeta_moment hp hb₀ hb' (by
    push_cast
    exact hbp)
  let n := 2 ^ k - 1
  let E := 4 * ∑' j : ℕ, 1 / (j : ℝ) ^ 2
  let c := (k : ℝ) + 2
  have he : 0 < E := by
    have hs := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)
    exact mul_pos (by norm_num) (hs.tsum_pos (fun _ => by positivity) 1 (by norm_num))
  have hc : 1 < c := by unfold c; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcb := sub_pos.mpr (hb'.trans hc)
  refine ⟨perronPolynomial n (fun s => riemannZeta₁ s ^ (2 ^ k) * LSeries g s / s),
    E + (D * B * ((k : ℝ) + 4) ^ (2 ^ k + 72 : ℕ) + 2 * D * (c - b)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_exists_zeta_height k (2 ^ k)] with w hw h
  intro N hN
  obtain ⟨Y, hy, hz⟩ := h
  have hy' : 1 ≤ Y := (one_le_pow₀ hw).trans hy.1.le
  refine le_trans (side_error (n := n) (by unfold n; omega) hw hb hb' hc hy' hg
    (right_bound (fun s hs => (hf s hs).1) hw hN rfl hy.1.le) ?_
    (horizontal_bound hw hb hc hb' hy' hD hz))
    (absorb_sides hw hb₀ (hb'.trans hc) hy' hy.2.le he.le hd hB)
  apply hleft hy' (by positivity)
  intro t
  have hne : (b : ℂ) + t * I ≠ 1 := by
    intro h
    have : b = 1 := by simpa using congrArg Complex.re h
    linarith
  rw [powerIntegrand_eq _ _ _ hne, norm_div, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hw), norm_mul, norm_pow,
    show ((b : ℂ) + t * I).re = b by simp, ← mul_div_assoc, mul_assoc (w ^ b) D,
    mul_comm D]
  gcongr
  exact hD _ (by simp)

end MetaMathlibExt

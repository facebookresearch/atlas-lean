/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein

/-!
# Alternating Catalan binomial sum and even-index generalized central binomial identity

Proves the two identities from Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations
and Related Sums*, INTEGERS 26 (2026), Article A19 (preprint arXiv:2412.00040):

- `MetaMathlibExt.sum_neg_one_pow_choose_two_pow_catalan` (Proposition 3), obtained by
  specializing `MetaMathlibExt.sum_neg_one_pow_choose_two_pow_gammaBinom` from
  `MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein` at `v = 2`;
- `MetaMathlibExt.sum_choose_two_mul_gammaBinom_even` (Theorem 19, equation (56)), obtained by
  integrating the even-part binomial identity on `[0, π]` through
  `MetaMathlibExt.integral_cos_half_cpow_mul_sin_half_cpow` and
  `MetaMathlibExt.intervalIntegrable_cos_half_cpow_mul_sin_half_cpow` from
  `MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral`.

Also carries `MetaMathlibExt.gammaBinom_zero_right` moved from the retired `KnuthOldSumWanted`.
-/

namespace MetaMathlibExt

open Finset MeasureTheory intervalIntegral

section Helpers

/-- The half-angle Beta integral value `∫₀^π cos(x/2)^a sin(x/2)^b dx` from
`integral_cos_half_cpow_mul_sin_half_cpow`. -/
private noncomputable def hJ (a b : ℂ) : ℂ :=
  (2 : ℂ) ^ (-a - b) * Real.pi * gammaBinom a (a / 2) * gammaBinom b (b / 2) *
    (gammaBinom ((a + b) / 2) (a / 2))⁻¹

private lemma sin_cos_half_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin (x / 2) ∧ 0 < Real.cos (x / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩⟩

private lemma sum_integral_eq_of_eqOn {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (F : ι → ℝ → ℂ) (G : κ → ℝ → ℂ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume 0 Real.pi)
    (hG : ∀ j ∈ t, IntervalIntegrable (G j) volume 0 Real.pi)
    (h : ∀ x ∈ Set.Ioo 0 Real.pi, ∑ i ∈ s, F i x = ∑ j ∈ t, G j x) :
    ∑ i ∈ s, ∫ x in (0 : ℝ)..Real.pi, F i x = ∑ j ∈ t, ∫ x in (0 : ℝ)..Real.pi, G j x := by
  rw [← intervalIntegral.integral_finsetSum hF, ← intervalIntegral.integral_finsetSum hG]
  apply intervalIntegral.integral_congr_uIoo
  rw [Set.uIoo_of_le Real.pi_pos.le]
  exact fun x hx ↦ h x hx

private lemma ofReal_cpow_add_natCast {c : ℝ} (hc : 0 < c) (a : ℂ) (n : ℕ) :
    (c : ℂ) ^ (a + n) = (c : ℂ) ^ a * (c : ℂ) ^ n := by
  rw [Complex.cpow_add _ _ (by exact_mod_cast hc.ne'), Complex.cpow_natCast]

private lemma cos_half_sq_eq (x : ℝ) :
    (Real.cos (x / 2) : ℂ) ^ 2 = 1 - (Real.sin (x / 2) : ℂ) ^ 2 := by
  have := Real.sin_sq_add_cos_sq (x / 2)
  have h : (Real.cos (x / 2) : ℂ) ^ 2 + (Real.sin (x / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by linarith : Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2 = 1)
  linear_combination h

private lemma gammaBinom_symm (u v : ℂ) : gammaBinom u v = gammaBinom u (u - v) := by
  unfold gammaBinom
  rw [sub_sub_cancel, mul_comm]

private lemma two_cpow_ne_zero (z : ℂ) : (2 : ℂ) ^ z ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; norm_num

private lemma two_cpow_sub_natCast (z : ℂ) (n : ℕ) : (2 : ℂ) ^ (z - n) = (2 : ℂ) ^ z / 2 ^ n := by
  rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_natCast]

private lemma pi_ne_zero' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

private lemma range_eq_Icc_zero (n : ℕ) : range (n + 1) = Icc 0 n := by
  ext k; simp only [mem_range, mem_Icc]; omega

private lemma sum_Icc_eq_sum_even {M : Type*} [AddCommMonoid M] (m r : ℕ) (h : ℕ → M)
    (hodd : ∀ k ∈ Icc m r, Odd k → h k = 0) :
    ∑ k ∈ Icc m r, h k = ∑ j ∈ Icc ((m + 1) / 2) (r / 2), h (2 * j) := by
  rw [← sum_filter_of_ne (p := Even) (fun k hk hne ↦ by
    by_contra he; exact hne (hodd k hk (Nat.not_even_iff_odd.mp he)))]
  have : (Icc m r).filter Even = (Icc ((m + 1) / 2) (r / 2)).image (2 * ·) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      exact ⟨j, ⟨by omega, by omega⟩, by ring⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  rw [this, sum_image (fun a _ b _ hab ↦ by simpa using hab)]

private lemma gB_central_nat (k : ℕ) :
    gammaBinom (2 * (k : ℂ)) (2 * (k : ℂ) / 2) = ((2 * k).choose k : ℂ) := by
  rw [show 2 * (k : ℂ) / 2 = k by ring, ← gammaBinom_natCast]
  push_cast
  rfl

private lemma gB_v2_a (k : ℕ) :
    gammaBinom (2 * (k : ℂ) + 2) ((2 * (k : ℂ) + 2) / 2) = ((2 * (k + 1)).choose (k + 1) : ℂ) := by
  rw [show 2 * (k : ℂ) + 2 = ((2 * (k + 1) : ℕ) : ℂ) by push_cast; ring,
    show ((2 * (k + 1) : ℕ) : ℂ) / 2 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, gammaBinom_natCast]

private lemma gB_v2_b (k : ℕ) : gammaBinom ((k : ℂ) + 2) (2 / 2) = (k : ℂ) + 2 := by
  rw [show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring,
    show (2 : ℂ) / 2 = ((1 : ℕ) : ℂ) by norm_num, gammaBinom_natCast, Nat.choose_one_right]

private lemma gB_v2_c (k : ℕ) : gammaBinom ((2 * (k : ℂ) + 2) / 2) k = (k : ℂ) + 1 := by
  rw [show (2 * (k : ℂ) + 2) / 2 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, gammaBinom_natCast,
    Nat.choose_succ_self_right]
  push_cast; ring

private lemma catalan_eq (k : ℕ) : (catalan k : ℂ) = ((2 * k).choose k : ℂ) / ((k : ℂ) + 1) := by
  have h := succ_mul_catalan_eq_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k : ℂ) + 1) * (catalan k : ℂ) = ((2 * k).choose k : ℂ) := by
    rw [← h]; push_cast; ring
  have hk : (k : ℂ) + 1 ≠ 0 := by norm_cast
  rw [← h']; field_simp

private lemma choose_succ_central_eq (k : ℕ) :
    ((2 * (k + 1)).choose (k + 1) : ℂ) = 2 * (2 * k + 1) * (catalan k : ℂ) := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom k, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k : ℂ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℂ) =
      ((k : ℂ) + 1) * (2 * (2 * k + 1) * (catalan k : ℂ)) := by
    exact_mod_cast (show (k + 1) * (2 * (k + 1)).choose (k + 1) =
      (k + 1) * (2 * (2 * k + 1) * catalan k) by rw [h]; ring)
  exact mul_left_cancel₀ (by norm_cast) h'

private lemma hJ_sum_eq {ι κ : Type*} (S : Finset ι) (T : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (α β : ι → ℕ) (γ δ : κ → ℕ) (v w : ℂ) (hv : -1 < v.re) (hw : -1 < w.re)
    (h : ∀ x ∈ Set.Ioo 0 Real.pi,
      ∑ i ∈ S, a i * (Real.cos (x / 2) : ℂ) ^ α i * (Real.sin (x / 2) : ℂ) ^ β i =
        ∑ j ∈ T, b j * (Real.cos (x / 2) : ℂ) ^ γ j * (Real.sin (x / 2) : ℂ) ^ δ j) :
    ∑ i ∈ S, a i * hJ (v + α i) (w + β i) = ∑ j ∈ T, b j * hJ (v + γ j) (w + δ j) := by
  have hr : ∀ u : ℂ, -1 < u.re → ∀ m : ℕ, -1 < (u + m).re := fun u hu m ↦ by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have eL : ∀ i ∈ S, a i * hJ (v + α i) (w + β i) = ∫ x in (0 : ℝ)..Real.pi,
      a i * ((Real.cos (x / 2) : ℂ) ^ (v + α i) * (Real.sin (x / 2) : ℂ) ^ (w + β i)) :=
    fun i _ ↦ by
      rw [intervalIntegral.integral_const_mul,
        integral_cos_half_cpow_mul_sin_half_cpow _ _ (hr v hv _) (hr w hw _)]
      rfl
  have eR : ∀ j ∈ T, b j * hJ (v + γ j) (w + δ j) = ∫ x in (0 : ℝ)..Real.pi,
      b j * ((Real.cos (x / 2) : ℂ) ^ (v + γ j) * (Real.sin (x / 2) : ℂ) ^ (w + δ j)) :=
    fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul,
        integral_cos_half_cpow_mul_sin_half_cpow _ _ (hr v hv _) (hr w hw _)]
      rfl
  rw [sum_congr rfl eL, sum_congr rfl eR]
  apply sum_integral_eq_of_eqOn
  · exact fun i _ ↦
      (intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (hr v hv _) (hr w hw _)).const_mul _
  · exact fun j _ ↦
      (intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (hr v hv _) (hr w hw _)).const_mul _
  · intro x hx
    obtain ⟨hs, hc⟩ := sin_cos_half_pos hx
    have hx' := h x hx
    calc ∑ i ∈ S, a i * ((Real.cos (x / 2) : ℂ) ^ (v + α i) * (Real.sin (x / 2) : ℂ) ^ (w + β i))
        = (∑ i ∈ S, a i * (Real.cos (x / 2) : ℂ) ^ α i * (Real.sin (x / 2) : ℂ) ^ β i) *
            ((Real.cos (x / 2) : ℂ) ^ v * (Real.sin (x / 2) : ℂ) ^ w) := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [ofReal_cpow_add_natCast hc, ofReal_cpow_add_natCast hs]
          ring
      _ = (∑ j ∈ T, b j * (Real.cos (x / 2) : ℂ) ^ γ j * (Real.sin (x / 2) : ℂ) ^ δ j) *
            ((Real.cos (x / 2) : ℂ) ^ v * (Real.sin (x / 2) : ℂ) ^ w) := by rw [hx']
      _ = _ := by
          rw [sum_mul]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [ofReal_cpow_add_natCast hc, ofReal_cpow_add_natCast hs]
          ring

private lemma even_sum (N : ℕ) (P Q : ℂ) :
    (P + Q) ^ N + (-P + Q) ^ N =
      2 * ∑ j ∈ range (N / 2 + 1), (N.choose (2 * j) : ℂ) * P ^ (2 * j) * Q ^ (N - 2 * j) := by
  rw [add_pow, add_pow, ← sum_add_distrib, range_eq_Icc_zero, range_eq_Icc_zero, mul_sum]
  rw [sum_Icc_eq_sum_even 0 N _ (fun m _ hm ↦ by rw [neg_pow, hm.neg_one_pow]; ring)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow, (even_two_mul j).neg_one_pow]
  ring

private lemma even_part_pt (n : ℕ) (X Y : ℂ) (h : X ^ 2 + Y ^ 2 = 1) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℂ) * X ^ (2 * k) * Y ^ (2 * n - 2 * k) =
      ∑ j ∈ range (n / 2 + 1), ((n.choose (2 * j) : ℂ) * 4 ^ j) * X ^ (2 * j) * Y ^ (2 * j) := by
  have A := even_sum (2 * n) X Y
  have B := even_sum n (2 * X * Y) 1
  rw [show 2 * n / 2 = n by omega] at A
  have h1 : (X + Y) ^ (2 * n) = (2 * X * Y + 1) ^ n := by
    rw [pow_mul]; congr 1; linear_combination h
  have h2 : (-X + Y) ^ (2 * n) = (-(2 * X * Y) + 1) ^ n := by
    rw [pow_mul]; congr 1; linear_combination h
  rw [h1, h2, B] at A
  have e : ∀ j ∈ range (n / 2 + 1), (n.choose (2 * j) : ℂ) * (2 * X * Y) ^ (2 * j) *
      1 ^ (n - 2 * j) = (n.choose (2 * j) : ℂ) * 4 ^ j * X ^ (2 * j) * Y ^ (2 * j) :=
    fun j _ ↦ by rw [one_pow, mul_pow, mul_pow, pow_mul 2 2 j]; norm_num; ring
  rw [sum_congr rfl e] at A
  linear_combination -A / 2

private lemma hJ_evenL (n k : ℕ) (hk : k ≤ n) (v : ℂ) :
    hJ (v + ((2 * k : ℕ) : ℂ)) (0 + ((2 * n - 2 * k : ℕ) : ℂ)) =
      2 ^ (-v) * Real.pi / 2 ^ (2 * n) * (((2 * (n - k)).choose (n - k) : ℂ) *
        gammaBinom (2 * k + v) ((2 * k + v) / 2) *
        (gammaBinom ((2 * n + v) / 2) ((n : ℂ) - k))⁻¹) := by
  unfold hJ
  have e1 : ((2 * n - 2 * k : ℕ) : ℂ) = 2 * ((n - k : ℕ) : ℂ) := by
    rw [show 2 * n - 2 * k = 2 * (n - k) by omega]; push_cast; ring
  have e2 : ((n - k : ℕ) : ℂ) = (n : ℂ) - k := Nat.cast_sub hk
  rw [e1, zero_add, gB_central_nat,
    show -(v + ((2 * k : ℕ) : ℂ)) - 2 * ((n - k : ℕ) : ℂ) = -v - ((2 * n : ℕ) : ℂ) by
      rw [e2]; push_cast; ring,
    two_cpow_sub_natCast, gammaBinom_symm ((v + ((2 * k : ℕ) : ℂ) + 2 * ((n - k : ℕ) : ℂ)) / 2),
    show (v + ((2 * k : ℕ) : ℂ) + 2 * ((n - k : ℕ) : ℂ)) / 2 = (2 * n + v) / 2 by
      rw [e2]; push_cast; ring,
    show (2 * (n : ℂ) + v) / 2 - (v + ((2 * k : ℕ) : ℂ)) / 2 = n - k by push_cast; ring,
    show v + ((2 * k : ℕ) : ℂ) = 2 * k + v by push_cast; ring]
  ring

private lemma hJ_evenR (j : ℕ) (v : ℂ) :
    hJ (v + ((2 * j : ℕ) : ℂ)) (0 + ((2 * j : ℕ) : ℂ)) =
      2 ^ (-v) * Real.pi / 2 ^ (4 * j) * (((2 * j).choose j : ℂ) *
        gammaBinom (2 * j + v) ((2 * j + v) / 2) * (gammaBinom ((4 * j + v) / 2) j)⁻¹) := by
  unfold hJ
  rw [zero_add, show ((2 * j : ℕ) : ℂ) = 2 * (j : ℂ) by push_cast; ring, gB_central_nat,
    show -(v + 2 * (j : ℂ)) - 2 * j = -v - ((4 * j : ℕ) : ℂ) by push_cast; ring,
    two_cpow_sub_natCast, gammaBinom_symm ((v + 2 * (j : ℂ) + 2 * j) / 2),
    show (v + 2 * (j : ℂ) + 2 * j) / 2 = (4 * j + v) / 2 by ring,
    show (4 * (j : ℂ) + v) / 2 - (v + 2 * j) / 2 = j by ring,
    show v + 2 * (j : ℂ) = 2 * j + v by ring]
  ring

end Helpers

@[expose] public section

/-- **The generalized binomial coefficient with lower argument zero.** For every complex number $u$
with $\operatorname{Re} u > -1$, the generalized binomial coefficient of complex arguments
$\binom{u}{0} = \Gamma(u+1)/(\Gamma(1)\,\Gamma(u+1))$ equals $1$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Section 2, equation (7). -/
public theorem gammaBinom_zero_right (u : ℂ) (hu : -1 < u.re) : gammaBinom u 0 = 1 := by
  have h : Complex.Gamma (u + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  simp [gammaBinom, Complex.Gamma_one, h]

/-- **Alternating binomial sum of Catalan numbers.** For every natural number $n$, in the
rational numbers

$$
\sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{2k+1}{k+2} \cdot \frac{2^{n+1}}{2^{2k}} C_k
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{C_k}{2^{2k}},
$$

where $C_k = \binom{2k}{k}/(k+1)$ is the $k$-th Catalan number.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 3 (`integers-2026-A19-prop-3`). -/
public theorem sum_neg_one_pow_choose_two_pow_catalan (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * (2 * k + 1) / (k + 2) *
        2 ^ (n + 1) / 2 ^ (2 * k) * catalan k =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) / 2 ^ (2 * k) * catalan k := by
  have h := sum_neg_one_pow_choose_two_pow_gammaBinom n 2 (by norm_num)
  simp only [Complex.ofReal_ofNat, gB_v2_a, gB_v2_b, gB_v2_c, choose_succ_central_eq] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [show (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * (2 * k + 1) / (k + 2) *
      2 ^ (n + 1) / 2 ^ (2 * k) * catalan k) =
      ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * 2 ^ n / 2 ^ (2 * k) *
        (2 * (2 * k + 1) * (catalan k : ℂ)) * ((k : ℂ) + 2)⁻¹ from
    sum_congr rfl fun k _ ↦ by ring, h]
  exact sum_congr rfl fun k _ ↦ by rw [catalan_eq]; ring

/-- **Even-index identity for generalized central binomial coefficients.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=0}^{n} \binom{2n}{2k} \binom{2(n-k)}{n-k} \binom{2k+v}{(2k+v)/2}
\binom{(2n+v)/2}{n-k}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} 2^{2n-2k} \binom{2k}{k}
\binom{2k+v}{(2k+v)/2} \binom{(4k+v)/2}{k}^{-1}.
$$

The paper states its one-parameter families for an arbitrary real $v$, but its proofs integrate
through Lemma 1 (`HalfAngleBetaIntegral.integral_cos_half_cpow_mul_sin_half_cpow`), whose
$k = 0$ integrand $\cos(x/2)^v \sin(x/2)^{2n}$ requires $\operatorname{Re} v > -1$ for
integrability near $x = \pi$ (and at negative integer $v \le -1$ the $k = 0$ factor
$\binom{v}{v/2} = \Gamma(v+1)/\Gamma(v/2+1)^2$ meets the poles of $\Gamma$). Accordingly, the
statement carries the hypothesis `-1 < v`.

This is equation (56) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 19 (`integers-2026-A19-thm-19`). -/
public theorem sum_choose_two_mul_gammaBinom_even (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        ((2 * n).choose (2 * k) : ℂ) * ((2 * (n - k)).choose (n - k) : ℂ) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom ((2 * n + v) / 2) ((n : ℂ) - k))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) * 2 ^ (2 * n - 2 * k) * ((2 * k).choose k : ℂ) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom ((4 * k + v) / 2) k)⁻¹ := by
  have hv' : -1 < (v : ℂ).re := by simpa using hv
  have key := hJ_sum_eq (range (n + 1)) (range (n / 2 + 1))
    (fun k ↦ ((2 * n).choose (2 * k) : ℂ)) (fun j ↦ (n.choose (2 * j) : ℂ) * 4 ^ j)
    (fun k ↦ 2 * k) (fun k ↦ 2 * n - 2 * k) (fun j ↦ 2 * j) (fun j ↦ 2 * j) (v : ℂ) 0 hv'
    (by simp) (fun x _ ↦ even_part_pt n _ _ (by rw [cos_half_sq_eq]; ring))
  beta_reduce at key
  have hK : (2 : ℂ) ^ (-(v : ℂ)) * Real.pi / 2 ^ (2 * n) ≠ 0 :=
    div_ne_zero (mul_ne_zero (two_cpow_ne_zero _) pi_ne_zero') (pow_ne_zero _ two_ne_zero)
  have eL : ∀ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℂ) *
      hJ ((v : ℂ) + ((2 * k : ℕ) : ℂ)) (0 + ((2 * n - 2 * k : ℕ) : ℂ)) =
      2 ^ (-(v : ℂ)) * Real.pi / 2 ^ (2 * n) *
        (((2 * n).choose (2 * k) : ℂ) * ((2 * (n - k)).choose (n - k) : ℂ) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom ((2 * n + v) / 2) ((n : ℂ) - k))⁻¹) := by
    intro k hk
    rw [hJ_evenL n k (by rw [mem_range] at hk; omega)]
    ring
  have eR : ∀ j ∈ range (n / 2 + 1), (n.choose (2 * j) : ℂ) * 4 ^ j *
      hJ ((v : ℂ) + ((2 * j : ℕ) : ℂ)) (0 + ((2 * j : ℕ) : ℂ)) =
      2 ^ (-(v : ℂ)) * Real.pi / 2 ^ (2 * n) *
        ((n.choose (2 * j) : ℂ) * 2 ^ (2 * n - 2 * j) * ((2 * j).choose j : ℂ) *
          gammaBinom (2 * j + v) ((2 * j + v) / 2) * (gammaBinom ((4 * j + v) / 2) j)⁻¹) := by
    intro j hj
    rw [mem_range] at hj
    rw [hJ_evenR]
    have e1 : (2 : ℂ) ^ (2 * n) = 2 ^ (2 * n - 2 * j) * 2 ^ (2 * j) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have e2 : (2 : ℂ) ^ (4 * j) = 2 ^ (2 * j) * 2 ^ (2 * j) := by rw [← pow_add]; ring_nf
    have e3 : (4 : ℂ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
    have h2 : (2 : ℂ) ^ (2 * j) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h3 : (2 : ℂ) ^ (2 * n - 2 * j) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [e1, e2, e3]
    field_simp
  rw [sum_congr rfl eL, sum_congr rfl eR, ← mul_sum, ← mul_sum] at key
  exact mul_left_cancel₀ hK key

end

end MetaMathlibExt

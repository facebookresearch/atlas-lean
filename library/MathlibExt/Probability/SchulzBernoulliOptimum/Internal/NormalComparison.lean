/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChernoffInformation
public import MathlibExt.Probability.SchulzBernoulliOptimum.Internal.BinomialTail
import MathlibExt.Analysis.ODE.TimeStepping.ThetaRule
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The binomial tail and the normal distribution function

For `n > 0`, `k ≤ n` and `0 < p < 1`, `err n k p` is the one-sided error of the normal approximation
at the lattice point `k` of the binomial law with `n` trials, multiplied by `√(2π)` and the standard
deviation. The bound `err n k p ≤ cE * (1 - 2 * (p * (1 - p)))` is called the target, and
`1 - binomTail n (k + 1) p` the lower tail at `p`. This module gives conditional bounds for the
error to the right of `k / n` and establishes the target for `0 < k < n` and `1/2 ≤ k / n ≤ p < 1`.
-/

open Real Set ProbabilityTheory Filter Topology
open MathlibExt.InformationTheory renaming bernoulliKL → kl

@[expose] public section

namespace BerryEsseenWanted.SchulzBernoulliOptimum.Internal

/-! ### Relative entropy -/

private lemma kl_self {K : ℝ} (hK : K ∈ Ioo (0 : ℝ) 1) : kl K K = 0 := by
  simp [kl, div_self hK.1.ne', div_self (sub_pos.mpr hK.2).ne']

/-- Derivative of `kl K p` in its second argument for `0 < K < 1` and `0 < p < 1`. -/
private lemma hasDerivAt_kl {K p : ℝ} (hK : K ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (kl K) ((p - K) / (p * (1 - p))) p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hK' : 0 < 1 - K := sub_pos.mpr hK.2
  have h₁ := ((hasDerivAt_const p K).div (hasDerivAt_id p) hp.1.ne').log
    (div_pos hK.1 hp.1).ne'
  have h₂ := ((hasDerivAt_const p (1 - K)).div ((hasDerivAt_id p).const_sub 1) hq.ne').log
    (div_pos hK' hq).ne'
  refine ((h₁.const_mul K).add (h₂.const_mul (1 - K))).congr_deriv ?_
  simp only [id, Pi.div_apply]
  have a₁ := hp.1.ne'
  have a₂ := hq.ne'
  have a₃ := hK.1.ne'
  have a₄ := hK'.ne'
  field_simp
  ring

private lemma kl_den_pos {K x : ℝ} (hK : 0 < K) (hKx : K ≤ x) (hx : x < 1) :
    0 < 3 * (x * (1 - x)) - (1 - 2 * x) * (x - K) := by
  have h₁ := mul_pos (hK.trans_le hKx) (sub_pos.mpr hx)
  rcases le_total x (1 / 2) with h | h
  · nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * x by linarith) hK.le]
  · nlinarith [mul_nonneg (show 0 ≤ 2 * x - 1 by linarith) (sub_nonneg.mpr hKx)]

/-- A rational lower bound for the relative entropy `kl K p` with numerator `3 * (p - K)²` when
`0 < K ≤ p < 1`. -/
private lemma kl_lower {K p : ℝ} (hK : 0 < K) (hKp : K ≤ p) (hp : p < 1) :
    3 * (p - K) ^ 2 / (2 * (3 * (p * (1 - p)) - (1 - 2 * p) * (p - K))) ≤ kl K p := by
  have hK1 : K ∈ Ioo (0 : ℝ) 1 := ⟨hK, hKp.trans_lt hp⟩
  have hD (x : ℝ) (hx : x ∈ Icc K p) : 0 < 3 * (x * (1 - x)) - (1 - 2 * x) * (x - K) :=
    kl_den_pos hK hx.1 (hx.2.trans_lt hp)
  let G := fun x ↦ kl K x - 3 * (x - K) ^ 2 / (2 * (3 * (x * (1 - x)) - (1 - 2 * x) * (x - K)))
  have dG (x : ℝ) (hx : x ∈ Icc K p) : HasDerivAt G ((x - K) / (x * (1 - x)) -
      3 * (x - K) * (2 * K + x - 2 * K * x - K ^ 2) /
        (3 * (x * (1 - x)) - (1 - 2 * x) * (x - K)) ^ 2) x := by
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hK.trans_le hx.1, hx.2.trans_lt hp⟩
    have hDx := (hD x hx).ne'
    have i := hasDerivAt_id x
    have d₁ := (((i.sub_const K).pow 2).const_mul 3)
    have d₂ := (((i.mul (i.const_sub 1)).const_mul 3).sub
      (((i.const_mul 2).const_sub 1).mul (i.sub_const K))).const_mul 2
    refine ((hasDerivAt_kl hK1 hx1).sub (d₁.div d₂ (by simpa using hDx))).congr_deriv ?_
    congr 1
    simp only [id, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  have h0 : G K = 0 := by simp [G, kl_self hK1]
  have hmono : G K ≤ G p := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc K p)
      (fun r hr ↦ (dG r hr).continuousAt.continuousWithinAt) _ _
      (left_mem_Icc.mpr hKp) (right_mem_Icc.mpr hKp) hKp
    · intro r hr
      rw [interior_Icc] at hr
      exact (dG r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := Ioo_subset_Icc_self hx
      rw [(dG x hx').deriv, sub_nonneg]
      have hv := mul_pos (hK.trans hx.1) (sub_pos.mpr (hx.2.trans hp))
      rw [div_le_div_iff₀ (pow_pos (hD x hx') 2) hv]
      have e₁ : (x - K) * (3 * (x * (1 - x)) - (1 - 2 * x) * (x - K)) ^ 2 -
          3 * (x - K) * (2 * K + x - 2 * K * x - K ^ 2) * (x * (1 - x)) =
          (x - K) ^ 3 * ((1 - 2 * x) ^ 2 + 3 * (x * (1 - x))) := by ring
      have := mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.1.le) 3)
        (add_nonneg (sq_nonneg (1 - 2 * x)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hv.le))
      linarith
  rw [h0] at hmono
  exact sub_nonneg.mp hmono

private lemma kl_pos {K p : ℝ} (hK : 0 < K) (hKp : K < p) (hp : p < 1) : 0 < kl K p := by
  refine lt_of_lt_of_le ?_ (kl_lower hK hKp.le hp)
  have h₁ := kl_den_pos hK hKp.le hp
  exact div_pos (by have := pow_pos (sub_pos.mpr hKp) 2; linarith) (by linarith)

private lemma hasDerivAt_sqrt_kl {K N p : ℝ} (hK : K ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hkl : 0 < kl K p) :
    HasDerivAt (fun p ↦ √(2 * N * kl K p)) (N * (p - K) / (p * (1 - p) * √(2 * N * kl K p))) p := by
  have h : 0 < 2 * N * kl K p := by positivity
  refine (((hasDerivAt_kl hK hp).const_mul (2 * N)).sqrt h.ne').congr_deriv ?_
  have a₁ := hp.1.ne'
  have a₂ := (sub_pos.mpr hp.2).ne'
  have a₃ := (sqrt_pos.mpr h).ne'
  field_simp

/-- The number `K * (3 - 2 * K) - x` is positive for `0 < x ≤ K < 1`. -/
lemma kl_den_pos' {K x : ℝ} (hK1 : K < 1) (hx0 : 0 < x) (hxK : x ≤ K) :
    0 < K * (3 - 2 * K) - x := by
  nlinarith [mul_pos (hx0.trans_le hxK) (sub_pos.mpr hK1)]

/-- An upper bound for the relative entropy `kl K p`, for `1/2 ≤ K < 1` and `0 < p ≤ K`. -/
lemma kl_upper {K p : ℝ} (hK : 1 / 2 ≤ K) (hK1 : K < 1) (hp : 0 < p) (hpK : p ≤ K) :
    kl K p ≤ K * (K - p) ^ 2 / (p * (K * (3 - 2 * K) - p)) := by
  have hK0 : 0 < K := by linarith
  have hD (x : ℝ) (hx : x ∈ Icc p K) : 0 < K * (3 - 2 * K) - x :=
    kl_den_pos' hK1 (hp.trans_le hx.1) hx.2
  let G := fun x ↦ K * (K - x) ^ 2 / (x * (K * (3 - 2 * K) - x)) - kl K x
  have dG (x : ℝ) (hx : x ∈ Icc p K) : HasDerivAt G
      (-(K ^ 2 * (K - x) * (K * (3 - 2 * K) - (2 * K - 1) * x)) /
        (x * (K * (3 - 2 * K) - x)) ^ 2 + (K - x) / (x * (1 - x))) x := by
    have hx0 : 0 < x := hp.trans_le hx.1
    have hx1 : x < 1 := hx.2.trans_lt hK1
    have hDx := (hD x hx).ne'
    have i := hasDerivAt_id x
    have d₁ := ((i.const_sub K).pow 2).const_mul K
    have d₂ := i.mul (i.const_sub (K * (3 - 2 * K)))
    refine ((d₁.div d₂ (mul_ne_zero hx0.ne' hDx)).sub
      (hasDerivAt_kl ⟨hK0, hK1⟩ ⟨hx0, hx1⟩)).congr_deriv ?_
    simp only [id, Pi.mul_apply, Pi.pow_apply]
    have e₁ : -((x - K) / (x * (1 - x))) = (K - x) / (x * (1 - x)) := by
      rw [← neg_div, neg_sub]
    rw [sub_eq_add_neg _ ((x - K) / (x * (1 - x))), e₁]
    congr 1
    congr 1
    norm_num
    ring
  have h0 : G K = 0 := by simp [G, kl_self ⟨hK0, hK1⟩]
  have hanti : G K ≤ G p := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc p K)
      (fun r hr ↦ (dG r hr).continuousAt.continuousWithinAt) _ _
      (left_mem_Icc.mpr hpK) (right_mem_Icc.mpr hpK) hpK
    · intro r hr
      rw [interior_Icc] at hr
      exact (dG r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := Ioo_subset_Icc_self hx
      have hx0 : 0 < x := hp.trans hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hu : 0 < K - x := sub_pos.mpr hx.2
      have hDx := hD x hx'
      rw [(dG x hx').deriv, neg_div, neg_add_nonpos_iff,
        div_le_div_iff₀ (mul_pos hx0 hx1) (pow_pos (mul_pos hx0 hDx) 2)]
      -- the difference of the two sides factors
      have hQ : 0 ≤ x ^ 2 - K * (5 - 5 * K + 2 * K ^ 2) * x + K ^ 2 * (3 - 2 * K) := by
        have h₁ : 0 ≤ (3 - 2 * K) * (1 - K) := mul_nonneg (by linarith) (by linarith)
        have h₂ : 0 ≤ K ^ 2 * ((2 * K - 1) * (1 - K)) :=
          mul_nonneg (sq_nonneg K) (mul_nonneg (by linarith) (by linarith))
        linarith only [mul_nonneg hu.le (mul_nonneg hK0.le h₁), mul_nonneg hu.le hu.le, h₂]
      have e : K ^ 2 * (K - x) * (K * (3 - 2 * K) - (2 * K - 1) * x) * (x * (1 - x)) -
          (K - x) * (x * (K * (3 - 2 * K) - x)) ^ 2 = x * (K - x) ^ 2 *
          (x ^ 2 - K * (5 - 5 * K + 2 * K ^ 2) * x + K ^ 2 * (3 - 2 * K)) := by ring
      have := mul_nonneg (mul_nonneg hx0.le (sq_nonneg (K - x))) hQ
      linarith
  rw [h0] at hanti
  exact sub_nonneg.mp hanti

/-- The relative entropy `kl K p` is positive for `0 < p < K < 1`. -/
lemma kl_pos_left {K p : ℝ} (hK1 : K < 1) (hp : 0 < p) (hpK : p < K) : 0 < kl K p := by
  have hK0 : 0 < K := hp.trans hpK
  have h := strictAntiOn_of_deriv_neg (convex_Icc p K) (f := kl K)
    (fun x hx ↦ (hasDerivAt_kl ⟨hK0, hK1⟩
      ⟨hp.trans_le hx.1, hx.2.trans_lt hK1⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hp.trans hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      rw [(hasDerivAt_kl ⟨hK0, hK1⟩ ⟨hx0, by linarith⟩).deriv]
      exact div_neg_of_neg_of_pos (by linarith [hx.2]) (mul_pos hx0 hx1))
    (left_mem_Icc.mpr hpK.le) (right_mem_Icc.mpr hpK.le) hpK
  rwa [kl_self ⟨hK0, hK1⟩] at h

/-! ### The tail and the normal distribution function -/

/-- For `k < n`, `0 < K < p < 1` and `N > 0`, an upper Gaussian bound for the lower tail assuming
the lower tail at `K` is at most one half and the stated affine inequality holds throughout
`(K, 1)`. -/
private lemma tail_le_gaussian {n k : ℕ} (hkn : k < n) {K N : ℝ} (hK : K ∈ Ioo (0 : ℝ) 1)
    (hN : 0 < N)
    (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2)
    (hNp : ∀ p ∈ Ioo K 1, 0 ≤ N * K - k - 2 / 3 + (n + 1 / 3 - N) * p)
    {p : ℝ} (hp : p ∈ Ioo K 1) :
    1 - binomTail n (k + 1) p ≤ cdf (gaussianReal 0 1) (-√(2 * N * kl K p)) := by
  have hnk : (0 : ℝ) < n - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have h01 (x : ℝ) (hx : x ∈ Ioo K 1) : x ∈ Ioo (0 : ℝ) 1 := ⟨hK.1.trans hx.1, hx.2⟩
  have hkl (x : ℝ) (hx : x ∈ Ioo K 1) : 0 < kl K x := kl_pos hK.1 hx.1 hx.2
  let W := fun x ↦ √(2 * N * kl K x)
  let G := fun x ↦ cdf (gaussianReal 0 1) (-W x) - (1 - binomTail n (k + 1) x)
  let num := fun x ↦ (√(2 * π))⁻¹ * exp (-(W x ^ 2 / 2)) * (N * (x - K) / (x * (1 - x) * W x))
  let g := fun x ↦ (n - k) * bmass n k x / (1 - x)
  have hW (x : ℝ) (hx : x ∈ Ioo K 1) : 0 < W x := sqrt_pos.mpr (by have := hkl x hx; positivity)
  have hg (x : ℝ) (hx : x ∈ Ioo K 1) : 0 < g x :=
    div_pos (mul_pos hnk (bmass_pos hkn.le (h01 x hx))) (sub_pos.mpr hx.2)
  have hnum (x : ℝ) (hx : x ∈ Ioo K 1) : 0 < num x := by
    have h₁ := hW x hx
    have h₂ := mul_pos (h01 x hx).1 (sub_pos.mpr hx.2)
    have h₃ := sub_pos.mpr hx.1
    positivity
  have dG (x : ℝ) (hx : x ∈ Ioo K 1) : HasDerivAt G (g x - num x) x := by
    have h₁ := (hasDerivAt_normal (-W x)).comp x
      (hasDerivAt_sqrt_kl hK hN (h01 x hx) (hkl x hx)).neg
    refine (h₁.sub ((hasDerivAt_tail hkn hx.2).const_sub 1)).congr_deriv ?_
    simp only [num, g, W]
    ring_nf
  -- the logarithm of the ratio of the two densities is monotone
  let L := fun x ↦ -(N * kl K x) + log (x - K) - log x - 1 / 2 * log (kl K x) - log (bmass n k x)
  have dL (x : ℝ) (hx : x ∈ Ioo K 1) :
      HasDerivAt L (-(N * ((x - K) / (x * (1 - x)))) + 1 / (x - K) -
      1 / x - 1 / 2 * ((x - K) / (x * (1 - x)) / kl K x) - (k - n * x) / (x * (1 - x))) x := by
    have hb := bmass_pos hkn.le (h01 x hx)
    refine (((((hasDerivAt_kl hK (h01 x hx)).const_mul N).neg.add
      (((hasDerivAt_id x).sub_const K).log (sub_pos.mpr hx.1).ne')).sub
      ((hasDerivAt_id x).log (h01 x hx).1.ne')).sub
      (((hasDerivAt_kl hK (h01 x hx)).log (hkl x hx).ne').const_mul (1 / 2))).sub
      ((hasDerivAt_bmass hkn.le (h01 x hx)).log hb.ne') |>.congr_deriv ?_
    simp only [id]
    field_simp
  have Lmono : MonotoneOn L (Ioo K 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo K 1)
      (fun r hr ↦ (dL r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioo] at hr
      exact (dL r hr).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(dL x hx).deriv]
      have hz := sub_pos.mpr hx.1
      have hv := mul_pos (h01 x hx).1 (sub_pos.mpr hx.2)
      have hl := hkl x hx
      have hD := kl_den_pos hK.1 hx.1.le hx.2
      have h₁ := kl_lower hK.1 hx.1.le hx.2
      rw [div_le_iff₀ (by linarith)] at h₁
      have h₂ : (x - K) / (2 * kl K x) ≤
          (3 * (x * (1 - x)) - (1 - 2 * x) * (x - K)) / (3 * (x - K)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith only [h₁]
      have h₃ : (3 * (x * (1 - x)) - (1 - 2 * x) * (x - K)) / (3 * (x - K)) =
          x * (1 - x) / (x - K) - (1 - 2 * x) / 3 := by
        have := hz.ne'
        field_simp
      have h₄ := hNp x hx
      have h₅ : -(N * ((x - K) / (x * (1 - x)))) + 1 / (x - K) - 1 / x -
          1 / 2 * ((x - K) / (x * (1 - x)) / kl K x) - (k - n * x) / (x * (1 - x)) =
          (x * (1 - x) / (x - K) - (1 - x) - (x - K) / (2 * kl K x) - N * (x - K) - k + n * x) /
            (x * (1 - x)) := by
        have a₁ := hz.ne'
        have a₂ := (h01 x hx).1.ne'
        have a₃ := (sub_pos.mpr hx.2).ne'
        have a₄ := hl.ne'
        field_simp
        ring
      rw [h₅]
      apply div_nonneg _ hv.le
      rw [h₃] at h₂
      linarith only [h₂, h₄]
  have hlog (x : ℝ) (hx : x ∈ Ioo K 1) :
      log (num x) - log (g x) = log ((√(2 * π))⁻¹ * N / (√(2 * N) * (n - k))) + L x := by
    have hz := sub_pos.mpr hx.1
    have a₂ := (h01 x hx).1
    have a₃ := sub_pos.mpr hx.2
    have hl := hkl x hx
    have hb := bmass_pos hkn.le (h01 x hx)
    have e₁ : W x ^ 2 / 2 = N * kl K x := by
      simp only [W]
      rw [sq_sqrt (by positivity)]
      ring
    have e₂ : W x = √(2 * N) * √(kl K x) := by
      simp only [W]
      rw [sqrt_mul (by positivity)]
    simp only [num, g, L]
    rw [e₁, e₂]
    have hs : 0 < √(kl K x) := sqrt_pos.mpr hl
    simp (disch := positivity) only [log_mul, log_div, log_exp, log_inv, log_sqrt]
    ring
  set c₀ := log ((√(2 * π))⁻¹ * N / (√(2 * N) * (n - k)))
  have cG : ContinuousOn G (Ico K 1) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have h₁ : ContinuousAt (kl K) x := (hasDerivAt_kl hK ⟨hK.1.trans_le hx.1, hx.2⟩).continuousAt
    have h₂ : ContinuousAt (fun x ↦ -W x) x := ((h₁.const_mul (2 * N)).sqrt).neg
    have h₃ : Continuous fun y ↦ cdf (gaussianReal 0 1) y :=
      continuous_cdf_gaussianReal 0 one_ne_zero
    have h₄ : ContinuousAt (fun x ↦ cdf (gaussianReal 0 1) (-W x)) x :=
      ContinuousAt.comp (g := fun y ↦ cdf (gaussianReal 0 1) y) (f := fun x ↦ -W x)
        h₃.continuousAt h₂
    exact h₄.sub ((continuous_binomTail n (k + 1)).continuousAt.const_sub 1)
  have hGK : 0 ≤ G K := by
    simp only [G, W]
    rw [kl_self hK]
    simp only [mul_zero, sqrt_zero, neg_zero]
    rw [cdf_gaussianReal_zero]
    linarith
  suffices h : 0 ≤ G p by simpa [G, W] using h
  rcases le_total (c₀ + L p) 0 with h | h
  · refine hGK.trans ?_
    apply monotoneOn_of_deriv_nonneg (convex_Icc K p)
      (cG.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hp.2⟩)
      _ _ (left_mem_Icc.mpr hp.1.le) (right_mem_Icc.mpr hp.1.le) hp.1.le
    all_goals
      intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo K 1 := ⟨hx.1, hx.2.trans hp.2⟩
    · exact (dG x hx').differentiableAt.differentiableWithinAt
    · rw [(dG x hx').deriv, sub_nonneg, ← log_le_log_iff (hnum x hx') (hg x hx'), ← sub_nonpos,
        hlog x hx']
      linarith [Lmono hx' hp hx.2.le]
  · have hanti (y : ℝ) (hy : y ∈ Ioo p 1) : -(1 - binomTail n (k + 1) y) ≤ G p := by
      have hle : G y ≤ G p := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc p y)
          (cG.mono fun x hx ↦ ⟨hp.1.le.trans hx.1, hx.2.trans_lt hy.2⟩)
          _ _ (left_mem_Icc.mpr hy.1.le) (right_mem_Icc.mpr hy.1.le) hy.1.le
        all_goals
          intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Ioo K 1 := ⟨hp.1.trans hx.1, hx.2.trans hy.2⟩
        · exact (dG x hx').differentiableAt.differentiableWithinAt
        · rw [(dG x hx').deriv, sub_nonpos, ← log_le_log_iff (hg x hx') (hnum x hx'),
            ← sub_nonneg, hlog x hx']
          linarith [Lmono hp hx' hx.1.le]
      refine le_trans ?_ hle
      simp only [G]
      linarith [cdf_nonneg (gaussianReal 0 1) (-W y)]
    have lim : Tendsto (fun y ↦ -(1 - binomTail n (k + 1) y)) (𝓝[<] 1) (𝓝 0) := by
      have h := ((continuous_binomTail n (k + 1)).tendsto 1).const_sub 1 |>.neg
      rw [binomTail_one_right (by omega), sub_self, neg_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsLT hp.2] with y hy using hanti y hy

/-- For `k < n`, `1/2 ≤ K = (k + 1/2) / n < 1`, `N * K = k + 1` and `0 < p < K`, a Gaussian upper
bound if the lower tail at `K` is at most one half. -/
lemma tail_le_gaussian_left {n k : ℕ} (hkn : k < n) {K N : ℝ} (hK : 1 / 2 ≤ K) (hK1 : K < 1)
    (hNK : N * K = k + 1) (hnK : n * K = k + 1 / 2)
    (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2) {p : ℝ} (hp : p ∈ Ioo 0 K) :
    1 - binomTail n (k + 1) p ≤ cdf (gaussianReal 0 1) (√(2 * N * kl K p)) := by
  have hK0 : 0 < K := by linarith
  have hKm : K ∈ Ioo (0 : ℝ) 1 := ⟨hK0, hK1⟩
  have hN : 0 < N := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hK0.le
    linarith
  have hnk : (0 : ℝ) < n - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have h01 (x : ℝ) (hx : x ∈ Ioo 0 K) : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hK1⟩
  have hkl (x : ℝ) (hx : x ∈ Ioo 0 K) : 0 < kl K x := kl_pos_left hK1 hx.1 hx.2
  let W := fun x ↦ √(2 * N * kl K x)
  let G := fun x ↦ cdf (gaussianReal 0 1) (W x) - (1 - binomTail n (k + 1) x)
  let num := fun x ↦ (√(2 * π))⁻¹ * exp (-(W x ^ 2 / 2)) * (N * (K - x) / (x * (1 - x) * W x))
  let g := fun x ↦ (n - k) * bmass n k x / (1 - x)
  have hW (x : ℝ) (hx : x ∈ Ioo 0 K) : 0 < W x := sqrt_pos.mpr (by have := hkl x hx; positivity)
  have hg (x : ℝ) (hx : x ∈ Ioo 0 K) : 0 < g x :=
    div_pos (mul_pos hnk (bmass_pos hkn.le (h01 x hx))) (sub_pos.mpr (h01 x hx).2)
  have hnum (x : ℝ) (hx : x ∈ Ioo 0 K) : 0 < num x := by
    have h₁ := hW x hx
    have h₂ := mul_pos (h01 x hx).1 (sub_pos.mpr (h01 x hx).2)
    have h₃ := sub_pos.mpr hx.2
    positivity
  have dG (x : ℝ) (hx : x ∈ Ioo 0 K) : HasDerivAt G (g x - num x) x := by
    have h₁ := (hasDerivAt_normal (W x)).comp x (hasDerivAt_sqrt_kl hKm hN (h01 x hx) (hkl x hx))
    refine (h₁.sub ((hasDerivAt_tail hkn (h01 x hx).2).const_sub 1)).congr_deriv ?_
    simp only [num, g, W]
    ring
  let L := fun x ↦ -(N * kl K x) + log (K - x) - log x - 1 / 2 * log (kl K x) - log (bmass n k x)
  have dL (x : ℝ) (hx : x ∈ Ioo 0 K) : HasDerivAt L (-(N * ((x - K) / (x * (1 - x)))) -
      1 / (K - x) - 1 / x - 1 / 2 * ((x - K) / (x * (1 - x)) / kl K x) -
        (k - n * x) / (x * (1 - x))) x := by
    have hb := bmass_pos hkn.le (h01 x hx)
    refine (((((hasDerivAt_kl hKm (h01 x hx)).const_mul N).neg.add
      (((hasDerivAt_id x).const_sub K).log (sub_pos.mpr hx.2).ne')).sub
      ((hasDerivAt_id x).log (h01 x hx).1.ne')).sub
      (((hasDerivAt_kl hKm (h01 x hx)).log (hkl x hx).ne').const_mul (1 / 2))).sub
      ((hasDerivAt_bmass hkn.le (h01 x hx)).log hb.ne') |>.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have Lmono : MonotoneOn L (Ioo 0 K) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 K)
      (fun r hr ↦ (dL r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioo] at hr
      exact (dL r hr).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(dL x hx).deriv]
      have hz := sub_pos.mpr hx.2
      have hx1 := sub_pos.mpr (h01 x hx).2
      have hv := mul_pos (h01 x hx).1 hx1
      have hl := hkl x hx
      have hD := kl_den_pos' hK1 hx.1 hx.2.le
      have h₁ := kl_upper hK hK1 hx.1 hx.2.le
      rw [le_div_iff₀ (mul_pos hx.1 hD)] at h₁
      have h₂ : x * (K * (3 - 2 * K) - x) / (2 * K * (K - x)) ≤ (K - x) / (2 * kl K x) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [h₁]
      have h₃ : x * (K * (3 - 2 * K) - x) / (2 * K * (K - x)) =
          x * (1 - x) / (K - x) + x * (1 - 2 * K) / (2 * K) := by
        have := hz.ne'
        field_simp
        ring
      have h₅ : -(N * ((x - K) / (x * (1 - x)))) - 1 / (K - x) - 1 / x -
          1 / 2 * ((x - K) / (x * (1 - x)) / kl K x) - (k - n * x) / (x * (1 - x)) =
          (-(x * (1 - x) / (K - x)) - (1 - x) + (K - x) / (2 * kl K x) + N * (K - x) - k + n * x) /
            (x * (1 - x)) := by
        have a₁ := hz.ne'
        have a₂ := (h01 x hx).1.ne'
        have a₃ := hx1.ne'
        have a₄ := hl.ne'
        field_simp
        ring
      rw [h₅]
      apply div_nonneg _ hv.le
      rw [h₃] at h₂
      -- `N = (k + 1) / K` and `n = (k + 1/2) / K`
      have e₁ : x * (1 - 2 * K) / (2 * K) = x / (2 * K) - x := by field_simp
      have e₂ : N * x = (k + 1) * (x / K) := by rw [← hNK]; field_simp
      have e₃ : n * x = (k + 1 / 2) * (x / K) := by rw [← hnK]; field_simp
      have e₄ : x / (2 * K) = 1 / 2 * (x / K) := by field_simp
      rw [e₁, e₄] at h₂
      have e₅ : N * (K - x) = k + 1 - (k + 1) * (x / K) := by rw [mul_sub, hNK, e₂]
      rw [e₅, e₃]
      linarith only [h₂]
  have hlog (x : ℝ) (hx : x ∈ Ioo 0 K) :
      log (num x) - log (g x) = log ((√(2 * π))⁻¹ * N / (√(2 * N) * (n - k))) + L x := by
    have hz := sub_pos.mpr hx.2
    have a₂ := (h01 x hx).1
    have a₃ := sub_pos.mpr (h01 x hx).2
    have hl := hkl x hx
    have hb := bmass_pos hkn.le (h01 x hx)
    have e₁ : W x ^ 2 / 2 = N * kl K x := by
      simp only [W]
      rw [sq_sqrt (by positivity)]
      ring
    have e₂ : W x = √(2 * N) * √(kl K x) := by
      simp only [W]
      rw [sqrt_mul (by positivity)]
    simp only [num, g, L]
    rw [e₁, e₂]
    have hs : 0 < √(kl K x) := sqrt_pos.mpr hl
    simp (disch := positivity) only [log_mul, log_div, log_exp, log_inv, log_sqrt]
    ring
  set c₀ := log ((√(2 * π))⁻¹ * N / (√(2 * N) * (n - k)))
  have hΦ : Continuous fun y ↦ cdf (gaussianReal 0 1) y :=
    continuous_cdf_gaussianReal 0 one_ne_zero
  have cG : ContinuousOn G (Ioc 0 K) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have h₁ : ContinuousAt (kl K) x :=
      (hasDerivAt_kl hKm ⟨hx.1, hx.2.trans_lt hK1⟩).continuousAt
    have h₂ : ContinuousAt (fun x ↦ W x) x := (h₁.const_mul (2 * N)).sqrt
    have h₄ : ContinuousAt (fun x ↦ cdf (gaussianReal 0 1) (W x)) x :=
      ContinuousAt.comp (g := fun y ↦ cdf (gaussianReal 0 1) y) (f := fun x ↦ W x)
        hΦ.continuousAt h₂
    exact h₄.sub ((continuous_binomTail n (k + 1)).continuousAt.const_sub 1)
  have hGK : 0 ≤ G K := by
    simp only [G, W]
    rw [kl_self hKm]
    simp only [mul_zero, sqrt_zero]
    rw [cdf_gaussianReal_zero]
    linarith
  suffices h : 0 ≤ G p by simpa [G, W] using h
  rcases le_total 0 (c₀ + L p) with h | h
  · refine hGK.trans ?_
    apply antitoneOn_of_deriv_nonpos (convex_Icc p K)
      (cG.mono fun x hx ↦ ⟨hp.1.trans_le hx.1, hx.2⟩)
      _ _ (left_mem_Icc.mpr hp.2.le) (right_mem_Icc.mpr hp.2.le) hp.2.le
    all_goals
      intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo 0 K := ⟨hp.1.trans hx.1, hx.2⟩
    · exact (dG x hx').differentiableAt.differentiableWithinAt
    · rw [(dG x hx').deriv, sub_nonpos, ← log_le_log_iff (hg x hx') (hnum x hx'),
        ← sub_nonneg, hlog x hx']
      linarith [Lmono hp hx' hx.1.le]
  · have hmono (y : ℝ) (hy : y ∈ Ioo 0 p) : cdf (gaussianReal 0 1) (W y) - 1 ≤ G p := by
      have hle : G y ≤ G p := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc y p)
          (cG.mono fun x hx ↦ ⟨hy.1.trans_le hx.1, hx.2.trans hp.2.le⟩)
          _ _ (left_mem_Icc.mpr hy.2.le) (right_mem_Icc.mpr hy.2.le) hy.2.le
        all_goals
          intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Ioo 0 K := ⟨hy.1.trans hx.1, hx.2.trans hp.2⟩
        · exact (dG x hx').differentiableAt.differentiableWithinAt
        · rw [(dG x hx').deriv, sub_nonneg, ← log_le_log_iff (hnum x hx') (hg x hx'),
            ← sub_nonpos, hlog x hx']
          linarith [Lmono hx' hp hx.2.le]
      refine le_trans ?_ hle
      have : 0 ≤ binomTail n (k + 1) y := by
        have h := monotoneOn_binomTail n (k + 1) (left_mem_Icc.mpr zero_le_one)
          (show y ∈ Icc (0 : ℝ) 1 from ⟨hy.1.le, (hy.2.trans hp.2).le.trans hK1.le⟩) hy.1.le
        rwa [binomTail_zero_right (by omega)] at h
      simp only [G]
      linarith
    have lim : Tendsto (fun y ↦ cdf (gaussianReal 0 1) (W y) - 1) (𝓝[>] 0) (𝓝 0) := by
      have l₁ : Tendsto (kl K) (𝓝[>] 0) atTop := by
        have t₁ : Tendsto (fun y ↦ K * (log K - log y)) (𝓝[>] 0) atTop := by
          apply Tendsto.const_mul_atTop hK0
          exact tendsto_atTop_add_const_left _ _
            (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
        have t₂ : Tendsto (fun y : ℝ ↦ (1 - K) * log ((1 - K) / (1 - y))) (𝓝[>] 0)
            (𝓝 ((1 - K) * log ((1 - K) / (1 - 0)))) := by
          have hq : (0 : ℝ) < 1 - K := by linarith
          have hc : ContinuousAt (fun y : ℝ ↦ (1 - K) * log ((1 - K) / (1 - y))) 0 := by
            apply ContinuousAt.mul continuousAt_const
            apply ContinuousAt.log _ (by simpa using hq.ne')
            have hd : Continuous fun y : ℝ ↦ (1 : ℝ) - y := by fun_prop
            exact ContinuousAt.div (f := fun _ ↦ 1 - K) (g := fun y : ℝ ↦ 1 - y)
              continuousAt_const hd.continuousAt (by norm_num)
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        refine (t₁.atTop_add t₂).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [kl, log_div hK0.ne' (ne_of_gt hy)]
      have l₂ : Tendsto W (𝓝[>] 0) atTop :=
        tendsto_sqrt_atTop.comp (l₁.const_mul_atTop (by positivity))
      have h := ((tendsto_cdf_atTop (gaussianReal 0 1)).comp l₂).sub_const 1
      rwa [sub_self] at h
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT hp.1] with y hy using hmono y hy

/-! ### Increments of the normal distribution function -/

/-- The standard normal distribution function, times `√(2π)`. -/
noncomputable def Psi (x : ℝ) : ℝ := √(2 * π) * cdf (gaussianReal 0 1) x

/-- The derivative of `Psi` at `x` is `exp (-x² / 2)`. -/
lemma hasDerivAt_Psi (x : ℝ) : HasDerivAt Psi (exp (-(x ^ 2 / 2))) x := by
  refine ((hasDerivAt_stdNormal_cdf x).const_mul (√(2 * π))).congr_deriv ?_
  have h : √(2 * π) * (√(2 * π))⁻¹ = 1 := mul_inv_cancel₀ sqrt_two_pi_pos.ne'
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  rw [← mul_assoc, h, one_mul]

/-- The reflection formula for `Psi`. -/
lemma Psi_neg (x : ℝ) : Psi (-x) = √(2 * π) - Psi x := by
  simp only [Psi]
  rw [cdf_gaussianReal_neg]
  ring

/-- For `x ≤ y`, the scaled normal distribution function satisfies `Psi x ≤ Psi y`. -/
lemma Psi_mono {x y : ℝ} (h : x ≤ y) : Psi x ≤ Psi y :=
  mul_le_mul_of_nonneg_left ((cdf (gaussianReal 0 1)).mono h) sqrt_two_pi_pos.le

/-- The value of `Psi` at `0`. -/
lemma Psi_zero : Psi 0 = √(2 * π) / 2 := by
  rw [Psi, cdf_gaussianReal_zero]; ring

/-- A Taylor upper bound of degree five for `Psi b - Psi a` when `a ≤ b`. -/
lemma Psi_sub_le_taylor {a b : ℝ} (hab : a ≤ b) :
    Psi b - Psi a ≤ (b - b ^ 3 / 6 + b ^ 5 / 40) - (a - a ^ 3 / 6 + a ^ 5 / 40) := by
  apply sub_le_sub_of_deriv hab (fun x _ ↦ hasDerivAt_Psi x)
    (g' := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 8)
  · intro x _
    refine (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 40)).congr_deriv ?_
    norm_num
    ring
  · intro x hx
    refine (MathlibExt.Analysis.ODE.TimeStepping.ThetaRule.exp_neg_le_quadratic
      (by positivity)).trans_eq ?_
    ring

/-- For `0 ≤ a ≤ b`, `Psi b - Psi a` is at most `(b - a) * exp (-a² / 2)`. -/
lemma Psi_sub_le_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Psi b - Psi a ≤ (b - a) * exp (-(a ^ 2 / 2)) := by
  have h := sub_le_sub_of_deriv (g := fun x ↦ x * exp (-(a ^ 2 / 2)))
    (g' := fun _ ↦ exp (-(a ^ 2 / 2))) hab (fun x _ ↦ hasDerivAt_Psi x)
    (fun x _ ↦ by simpa using (hasDerivAt_id x).mul_const (exp (-(a ^ 2 / 2))))
    (fun x hx ↦ exp_le_exp.mpr (by nlinarith [hx.1]))
  linarith

private lemma Psi_le_linear {y : ℝ} (hy : 0 ≤ y) : Psi y ≤ √(2 * π) / 2 + y := by
  have h := Psi_sub_le_mul le_rfl hy
  rw [Psi_zero, zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one, sub_zero] at h
  linarith

/-- For `0 < s ≤ s' ≤ s * (1 + A² / (2 * s²))` and `A ≥ 0`, the Gaussian mass of
`[t / s', (t + A) / s]` is nonincreasing for `t ≥ 0`. -/
private lemma Psi_window_anti {A s s' z ζ : ℝ} (hs : 0 < s) (hss : s ≤ s') (hA : 0 ≤ A)
    (hsA : s' ≤ s * (1 + A ^ 2 / (2 * s ^ 2))) (hz : 0 ≤ z) (hzζ : z ≤ ζ) :
    Psi ((ζ + A) / s) - Psi (ζ / s') ≤ Psi ((z + A) / s) - Psi (z / s') := by
  have hs' : 0 < s' := hs.trans_le hss
  have h := sub_le_sub_of_deriv (f := fun t ↦ Psi ((t + A) / s))
    (f' := fun t ↦ exp (-(((t + A) / s) ^ 2 / 2)) * (1 / s)) (g := fun t ↦ Psi (t / s'))
    (g' := fun t ↦ exp (-((t / s') ^ 2 / 2)) * (1 / s')) hzζ
    (fun x _ ↦ (hasDerivAt_Psi _).comp x (((hasDerivAt_id x).add_const A).div_const s))
    (fun x _ ↦ (hasDerivAt_Psi _).comp x ((hasDerivAt_id x).div_const s')) (by
      intro x hx
      have hx0 : 0 ≤ x := hz.trans hx.1.le
      have h₁ : (x / s') ^ 2 ≤ (x / s) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hx0 hs'.le) (div_le_div_of_nonneg_left hx0 hs hss) 2
      have h₂ : (x / s) ^ 2 + A ^ 2 / s ^ 2 ≤ ((x + A) / s) ^ 2 := by
        have e : ((x + A) / s) ^ 2 - ((x / s) ^ 2 + A ^ 2 / s ^ 2) = 2 * x * A / s ^ 2 := by
          field_simp
          ring
        have : 0 ≤ 2 * x * A / s ^ 2 := by positivity
        linarith
      have h₃ : exp (-(((x + A) / s) ^ 2 / 2)) ≤
          exp (-((x / s') ^ 2 / 2)) * exp (-(A ^ 2 / (2 * s ^ 2))) := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        have e : A ^ 2 / (2 * s ^ 2) = A ^ 2 / s ^ 2 / 2 := by field_simp
        rw [e]
        linarith
      have h₄ : exp (-(A ^ 2 / (2 * s ^ 2))) * (1 / s) ≤ 1 / s' := by
        rw [exp_neg, mul_one_div, div_le_div_iff₀ hs hs', one_mul]
        have h₅ := Real.add_one_le_exp (A ^ 2 / (2 * s ^ 2))
        have h₆ : s' ≤ s * exp (A ^ 2 / (2 * s ^ 2)) :=
          hsA.trans (mul_le_mul_of_nonneg_left (by linarith) hs.le)
        rw [inv_mul_le_iff₀ (exp_pos _)]
        linarith
      calc _ ≤ exp (-((x / s') ^ 2 / 2)) * exp (-(A ^ 2 / (2 * s ^ 2))) * (1 / s) :=
            mul_le_mul_of_nonneg_right h₃ (by positivity)
        _ = exp (-((x / s') ^ 2 / 2)) * (exp (-(A ^ 2 / (2 * s ^ 2))) * (1 / s)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (exp_pos _).le)
  linarith

private lemma sqrt_ratio {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 < v) :
    √((n + 1 / 3) * v) ≤ √(n * v) * (1 + 1 / (6 * n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnv : 0 < n * v := mul_pos hn' hv
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt hnv.le]
  have : (n + 1 / 3) * v = n * v * (1 + 1 / (3 * n)) := by field_simp
  rw [this]
  apply mul_le_mul_of_nonneg_left _ hnv.le
  have e : (1 + 1 / (6 * n : ℝ)) ^ 2 = 1 + 1 / (3 * n) + (1 / (6 * n)) ^ 2 := by
    field_simp
    ring
  rw [e]
  linarith only [sq_nonneg (1 / (6 * n : ℝ))]

/-- A polynomial upper bound for a scaled increment of `Psi` when `n > 0`, `0 < v ≤ 1/4`, `A ≥ 1/3`
and `0 ≤ z ≤ ζ`. -/
lemma window_le_poly {n : ℕ} (hn : 0 < n) {v A z ζ : ℝ} (hv : 0 < v) (hv4 : v ≤ 1 / 4)
    (hA : 1 / 3 ≤ A) (hz : 0 ≤ z) (hzζ : z ≤ ζ) :
    √(n * v) * (Psi ((ζ + A) / √(n * v)) - Psi (ζ / √((n + 1 / 3) * v))) ≤
      A + z / (6 * n) - (A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / (6 * (n * v)) +
        (z + A) ^ 5 / (40 * (n * v) ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnv : 0 < n * v := mul_pos hn' hv
  have hN : (0 : ℝ) < n + 1 / 3 := by linarith
  have hNv : 0 < (n + 1 / 3) * v := mul_pos hN hv
  have hs : 0 < √(n * v) := sqrt_pos.mpr hnv
  have hs2 : √(n * v) ^ 2 = n * v := sq_sqrt hnv.le
  have hs' : 0 < √((n + 1 / 3) * v) := sqrt_pos.mpr hNv
  have hs2' : √((n + 1 / 3) * v) ^ 2 = (n + 1 / 3) * v := sq_sqrt hNv.le
  have hle : √(n * v) ≤ √((n + 1 / 3) * v) := sqrt_le_sqrt (by linarith only [hv])
  have hs6 := sqrt_ratio hn hv
  have hsA : √((n + 1 / 3) * v) ≤ √(n * v) * (1 + A ^ 2 / (2 * √(n * v) ^ 2)) := by
    refine hs6.trans (mul_le_mul_of_nonneg_left ?_ hs.le)
    rw [hs2]
    have : 1 / (6 * n) ≤ A ^ 2 / (2 * (n * v)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h9 : 2 * v ≤ A ^ 2 * 6 := by nlinarith only [hv4, hA]
      linarith only [mul_le_mul_of_nonneg_left h9 hn'.le]
    linarith
  have h₁ := Psi_window_anti hs hle (by linarith : 0 ≤ A) hsA hz hzζ
  have hY : z / √((n + 1 / 3) * v) ≤ (z + A) / √(n * v) :=
    div_le_div₀ (by linarith) (by linarith) hs hle
  have h₂ := Psi_sub_le_taylor hY
  set b := (z + A) / √(n * v) with hb
  set y := z / √((n + 1 / 3) * v) with hy
  have hsb : √(n * v) * b = z + A := by rw [hb]; field_simp
  have hy0 : 0 ≤ y := by positivity
  have hyz : z * (1 - 1 / (6 * n)) ≤ √(n * v) * y := by
    have h₃ : √((n + 1 / 3) * v) * y = z := by rw [hy]; field_simp
    have h₄ : z ≤ √(n * v) * (1 + 1 / (6 * n)) * y := by
      rw [← h₃]; exact mul_le_mul_of_nonneg_right hs6 hy0
    have h₅ : 0 ≤ 1 / (6 * n : ℝ) := by positivity
    have h₆ : √(n * v) * y ≤ z := by
      calc _ ≤ √((n + 1 / 3) * v) * y := mul_le_mul_of_nonneg_right hle hy0
        _ = z := h₃
    nlinarith only [hz, hs, hle, hs6, h₃, h₆]
  have hy3 : √(n * v) * y ^ 3 ≤ z ^ 3 / (n * v) := by
    have h₆ : √(n * v) * y ≤ z := by
      calc _ ≤ √((n + 1 / 3) * v) * y := mul_le_mul_of_nonneg_right hle hy0
        _ = z := by rw [hy]; field_simp
    rw [le_div_iff₀ hnv]
    have := pow_le_pow_left₀ (mul_nonneg hs.le hy0) h₆ 3
    calc _ = (√(n * v) * y) ^ 3 := by linear_combination (-(√(n * v) * y ^ 3)) * hs2
      _ ≤ _ := this
  have hb3 : √(n * v) * b ^ 3 = (z + A) ^ 3 / (n * v) := by
    rw [eq_div_iff hnv.ne', ← hsb]
    nth_rw 2 [← hs2]
    ring
  have hb5 : √(n * v) * b ^ 5 = (z + A) ^ 5 / (n * v) ^ 2 := by
    rw [eq_div_iff (pow_pos hnv 2).ne', ← hsb]
    nth_rw 2 [← hs2]
    ring
  have hy5 : 0 ≤ √(n * v) * y ^ 5 := by positivity
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) hs.le
  refine h₃.trans ?_
  have e₁ : √(n * v) * (b - b ^ 3 / 6 + b ^ 5 / 40 - (y - y ^ 3 / 6 + y ^ 5 / 40)) =
      √(n * v) * b - √(n * v) * b ^ 3 / 6 + √(n * v) * b ^ 5 / 40 -
        √(n * v) * y + √(n * v) * y ^ 3 / 6 - √(n * v) * y ^ 5 / 40 := by ring
  rw [e₁, hsb, hb3, hb5]
  have e₂ : (z + A) ^ 3 / (n * v) / 6 - z ^ 3 / (n * v) / 6 =
      (A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / (6 * (n * v)) := by
    field_simp
    ring
  have e₃ : (z + A) ^ 5 / (n * v) ^ 2 / 40 = (z + A) ^ 5 / (40 * (n * v) ^ 2) := by
    field_simp
  have e₄ : z * (1 - 1 / (6 * n)) = z - z / (6 * n) := by field_simp
  rw [e₃]
  rw [e₄] at hyz
  linarith only [hyz, hy3, hy5, e₂]

/-- For `n > 0`, `v > 0`, `A ≥ 0` and `ζ ≥ 0`, the scaled Gaussian window is at most
`(A + ζ / (6 * n))` times the scaled density `exp (-(ζ² / (2 * ((n + 1/3) * v))))` at its left
end. -/
private lemma window_le_exp {n : ℕ} (hn : 0 < n) {v A ζ : ℝ} (hv : 0 < v) (hA : 0 ≤ A)
    (hζ : 0 ≤ ζ) :
    √(n * v) * (Psi ((ζ + A) / √(n * v)) - Psi (ζ / √((n + 1 / 3) * v))) ≤
      (A + ζ / (6 * n)) * exp (-(ζ ^ 2 / (2 * ((n + 1 / 3) * v)))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnv : 0 < n * v := mul_pos hn' hv
  have hNv : 0 < (n + 1 / 3) * v := by positivity
  have hs : 0 < √(n * v) := sqrt_pos.mpr hnv
  have hs' : 0 < √((n + 1 / 3) * v) := sqrt_pos.mpr hNv
  have hle : √(n * v) ≤ √((n + 1 / 3) * v) := sqrt_le_sqrt (by nlinarith)
  have h₁ := Psi_sub_le_mul (a := ζ / √((n + 1 / 3) * v)) (b := (ζ + A) / √(n * v))
    (by positivity) (div_le_div₀ (by linarith) (by linarith) hs hle)
  have e₁ : (ζ / √((n + 1 / 3) * v)) ^ 2 / 2 = ζ ^ 2 / (2 * ((n + 1 / 3) * v)) := by
    rw [div_pow, sq_sqrt hNv.le]
    field_simp
  rw [e₁] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ hs.le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h₂ : √(n * v) * ((ζ + A) / √(n * v)) = ζ + A := by field_simp
  have h₃ : ζ ≤ √(n * v) * (1 + 1 / (6 * n)) * (ζ / √((n + 1 / 3) * v)) := by
    calc ζ = √((n + 1 / 3) * v) * (ζ / √((n + 1 / 3) * v)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_ratio hn hv) (by positivity)
  have h₄ : √(n * v) * (ζ / √((n + 1 / 3) * v)) ≤ ζ := by
    calc _ ≤ √((n + 1 / 3) * v) * (ζ / √((n + 1 / 3) * v)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ζ := by field_simp
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1 / (6 * n : ℝ) by positivity)
  have e₂ : 1 / (6 * n : ℝ) * ζ = ζ / (6 * n) := by ring
  linarith only [h₂, h₃, h₅, e₂]

/-- For `n > 0`, `0 < v ≤ 1/4`, `A ≥ 1/3` and `ζ ≥ 0`, the Gaussian window has scaled mass at most
`A`. -/
private lemma window_le {n : ℕ} (hn : 0 < n) {v A ζ : ℝ} (hv : 0 < v) (hv4 : v ≤ 1 / 4)
    (hA : 1 / 3 ≤ A) (hζ : 0 ≤ ζ) :
    √(n * v) * (Psi ((ζ + A) / √(n * v)) - Psi (ζ / √((n + 1 / 3) * v))) ≤ A := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnv : 0 < n * v := mul_pos hn' hv
  have hs : 0 < √(n * v) := sqrt_pos.mpr hnv
  have hle : √(n * v) ≤ √((n + 1 / 3) * v) := sqrt_le_sqrt (by nlinarith)
  have hsA : √((n + 1 / 3) * v) ≤ √(n * v) * (1 + A ^ 2 / (2 * √(n * v) ^ 2)) := by
    refine (sqrt_ratio hn hv).trans (mul_le_mul_of_nonneg_left ?_ hs.le)
    rw [sq_sqrt hnv.le]
    have : 1 / (6 * n) ≤ A ^ 2 / (2 * (n * v)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h9 : 2 * v ≤ A ^ 2 * 6 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left h9 hn'.le]
    linarith
  have h₁ := Psi_window_anti hs hle (by linarith : 0 ≤ A) hsA le_rfl hζ
  have h₂ := window_le_exp hn hv (by linarith : 0 ≤ A) le_rfl
  refine (mul_le_mul_of_nonneg_left h₁ hs.le).trans (h₂.trans_eq ?_)
  simp

/-- A polynomial bound for `√σ2 * (Psi (θ / √σ2) - Psi 0)`, uniform in `n > 0`, `1/2 ≤ σ2 ≤ n / 4`
and `0 ≤ θ ≤ 3/4`. -/
lemma window_normal {n σ2 θ : ℝ} (hn : 0 < n) (hσ : 1 / 2 ≤ σ2) (hσ4 : σ2 ≤ n / 4)
    (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 3 / 4) :
    √σ2 * (Psi (θ / √σ2) - Psi 0) ≤ θ - 2 / 3 * θ ^ 3 / n + 2 / 5 * θ ^ 5 / n ^ 2 := by
  have hσ0 : 0 < σ2 := by linarith
  have hs : 0 < √σ2 := sqrt_pos.mpr hσ0
  have hs2 : √σ2 ^ 2 = σ2 := sq_sqrt hσ0.le
  have h₁ := Psi_sub_le_taylor (show 0 ≤ θ / √σ2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hs.le
  refine h₂.trans ?_
  have e₁ : √σ2 *
      (θ / √σ2 - (θ / √σ2) ^ 3 / 6 + (θ / √σ2) ^ 5 / 40 - (0 - 0 ^ 3 / 6 + 0 ^ 5 / 40)) =
      θ - θ ^ 3 / (6 * √σ2 ^ 2) + θ ^ 5 / (40 * (√σ2 ^ 2) ^ 2) := by
    field_simp
    ring
  rw [e₁, hs2]
  -- monotonicity in the variance
  obtain ⟨s, hsd⟩ : ∃ s, s = 1 / σ2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / n := ⟨_, rfl⟩
  have hs1 : s ≤ 2 := by rw [hsd, div_le_iff₀ hσ0]; linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hsr : 4 * r ≤ s := by
    rw [hsd, hr, mul_one_div, div_le_div_iff₀ hn hσ0]
    linarith
  have e₂ : θ ^ 3 / (6 * σ2) = θ ^ 3 * s / 6 := by rw [hsd]; field_simp
  have e₃ : θ ^ 5 / (40 * σ2 ^ 2) = θ ^ 5 * s ^ 2 / 40 := by rw [hsd]; field_simp
  have e₄ : 2 / 3 * θ ^ 3 / n = 2 / 3 * θ ^ 3 * r := by rw [hr]; ring
  have e₅ : 2 / 5 * θ ^ 5 / n ^ 2 = 2 / 5 * θ ^ 5 * r ^ 2 := by rw [hr]; field_simp
  rw [e₂, e₃, e₄, e₅]
  have h₃ : 0 ≤ θ ^ 3 * (s - 4 * r) * (1 / 6 - θ ^ 2 * (s + 4 * r) / 40) := by
    apply mul_nonneg (mul_nonneg (pow_nonneg hθ 3) (sub_nonneg.mpr hsr))
    have : θ ^ 2 ≤ (3 / 4) ^ 2 := pow_le_pow_left₀ hθ hθ1 2
    have h₄ : θ ^ 2 * (s + 4 * r) ≤ (3 / 4) ^ 2 * 4 :=
      mul_le_mul this (by linarith only [hs1, hsr]) (by linarith only [hr0, hsr]) (by norm_num)
    linarith only [h₄]
  linarith only [h₃]

/-- For `n > 0`, `0 < v ≤ 1/4`, `A ≥ 0`, `u ≥ 0` and `N = n + 1/3`, the scaled Gaussian window is at
most `(A + N * u / (6 * n)) / (1 + 2 * N * u²)`. -/
private lemma window_le_decay {n : ℕ} (hn : 0 < n) {v A u : ℝ} (hv : 0 < v) (hv4 : v ≤ 1 / 4)
    (hA : 0 ≤ A) (hu : 0 ≤ u) :
    √(n * v) * (Psi (((n + 1 / 3) * u + A) / √(n * v)) -
      Psi ((n + 1 / 3) * u / √((n + 1 / 3) * v))) * (1 + 2 * (n + 1 / 3) * u ^ 2) ≤
      A + (n + 1 / 3) / (6 * n) * u := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (0 : ℝ) < n + 1 / 3 := by positivity
  have h₁ := window_le_exp hn hv hA (show 0 ≤ ((n : ℝ) + 1 / 3) * u by positivity)
  have hx : 2 * (n + 1 / 3) * u ^ 2 ≤ ((n + 1 / 3) * u) ^ 2 / (2 * ((n + 1 / 3) * v)) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ (n + 1 / 3 : ℝ) ^ 2 * u ^ 2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left hv4 this]
  have h₂ : exp (-(((n + 1 / 3) * u) ^ 2 / (2 * ((n + 1 / 3) * v)))) *
      (1 + 2 * (n + 1 / 3) * u ^ 2) ≤ 1 := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    have := Real.add_one_le_exp (((n + 1 / 3) * u) ^ 2 / (2 * ((n + 1 / 3) * v)))
    linarith
  have hB : 0 ≤ A + (n + 1 / 3) * u / (6 * n) := by positivity
  calc _ ≤ (A + (n + 1 / 3) * u / (6 * n)) *
        exp (-(((n + 1 / 3) * u) ^ 2 / (2 * ((n + 1 / 3) * v)))) *
          (1 + 2 * (n + 1 / 3) * u ^ 2) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (A + (n + 1 / 3) * u / (6 * n)) * (exp (-(((n + 1 / 3) * u) ^ 2 /
        (2 * ((n + 1 / 3) * v)))) * (1 + 2 * (n + 1 / 3) * u ^ 2)) := by ring
    _ ≤ (A + (n + 1 / 3) * u / (6 * n)) * 1 := mul_le_mul_of_nonneg_left h₂ hB
    _ = _ := by ring

/-! ### The scaled error and its bound -/

/-- Esseen's constant `(√10 + 3) / (6 √(2π))`, times `√(2π)`. -/
noncomputable def cE : ℝ := (√10 + 3) / 6

/-- A rational lower bound for `cE`. -/
lemma cE_lower : 1027 / 1000 ≤ cE := by
  have h : (3.162 : ℝ) ≤ √10 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold cE
  linarith

/-- The target as a tangent parabola. -/
private lemma cE_identity (p : ℝ) :
    cE * (1 - 2 * (p * (1 - p))) = (2 - p) / 3 + 2 * cE * (p - (4 - √10) / 2) ^ 2 := by
  have h : √10 ^ 2 = 10 := sq_sqrt (by norm_num)
  unfold cE
  linear_combination (-(√10 / 12) - p / 3 + 5 / 12) * h

/-- The number `cE * (1 - 2 * (p * (1 - p)))` is at least `(2 - p) / 3`. -/
lemma target_ge (p : ℝ) : (2 - p) / 3 ≤ cE * (1 - 2 * (p * (1 - p))) := by
  rw [cE_identity]
  have := mul_nonneg (show 0 ≤ 2 * cE by linarith [cE_lower]) (sq_nonneg (p - (4 - √10) / 2))
  linarith

/-- A lower bound for `cE * (1 - 2 * (p * (1 - p)))`, quadratic in `2 * p - 1`. -/
lemma target_ge_half (p : ℝ) :
    1027 / 2000 * (1 + (2 * p - 1) ^ 2) ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have h : 1 - 2 * (p * (1 - p)) = (1 + (2 * p - 1) ^ 2) / 2 := by ring
  rw [h]
  have := mul_le_mul_of_nonneg_right cE_lower (show 0 ≤ (1 + (2 * p - 1) ^ 2) / 2 by positivity)
  linarith

private lemma p0_ge : 4188 / 10000 ≤ (4 - √10) / 2 := by
  have h : √10 ≤ 31624 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

/-- For `p ≤ 4188/10000`, a lower bound for `cE * (1 - 2 * (p * (1 - p)))`, quadratic in
`4188/10000 - p`. -/
lemma target_ge_parabola {p : ℝ} (hp : p ≤ 4188 / 10000) :
    (2 - p) / 3 + 2054 / 1000 * (4188 / 10000 - p) ^ 2 ≤ cE * (1 - 2 * (p * (1 - p))) := by
  rw [cE_identity]
  have h₁ : (4188 / 10000 - p) ^ 2 ≤ (p - (4 - √10) / 2) ^ 2 := by
    have := p0_ge
    rw [← neg_sq (p - (4 - √10) / 2)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h₂ := mul_le_mul (show 2054 / 1000 ≤ 2 * cE by linarith [cE_lower]) h₁ (sq_nonneg _)
    (by linarith [cE_lower])
  linarith

/-- For `n > 0`, `k ≤ n` and `0 < p < 1`, the binomial lower tail at `k` minus its normal
approximation, scaled by `√(2π)` times the standard deviation. -/
noncomputable def err (n k : ℕ) (p : ℝ) : ℝ :=
  √(n * (p * (1 - p))) * (√(2 * π) * (1 - binomTail n (k + 1) p) -
    Psi (((k : ℝ) - n * p) / √(n * (p * (1 - p)))))

/-! ### The error right of a point where the lower tail is at most one half -/

private lemma mul_exp_neg_half_le {u : ℝ} : u * exp (-(u / 2)) ≤ 3 / 4 := by
  have h := Real.mul_exp_neg_le_exp_neg_one (u / 2)
  have h₁ : exp (-1) ≤ 3 / 8 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
    linarith only [Real.exp_one_gt_d9]
  linarith only [h, h₁]

/-- A bound for the gap between the linear and square-root expressions when `N, v, z > 0` and
`e ≥ 0`. -/
private lemma right_gap {N v z e : ℝ} (hN : 0 < N) (hv : 0 < v) (hz : 0 < z) (he : 0 ≤ e) :
    √(3 * N * z ^ 2 / (3 * v + e * z)) ≤ N * z / √(N * v) ∧
      √(N * v) * (N * z / √(N * v) - √(3 * N * z ^ 2 / (3 * v + e * z))) ≤
        e / 3 * (3 * N * z ^ 2 / (3 * v + e * z)) := by
  have hNv : 0 < N * v := mul_pos hN hv
  have hs : 0 < √(N * v) := sqrt_pos.mpr hNv
  have hs2 : √(N * v) ^ 2 = N * v := sq_sqrt hNv.le
  have hD : 0 < 3 * v + e * z := by positivity
  set u := 3 * N * z ^ 2 / (3 * v + e * z) with hu
  have hu0 : 0 < u := by positivity
  have ha : 0 < √u := sqrt_pos.mpr hu0
  have ha2 : √u ^ 2 = u := sq_sqrt hu0.le
  have hY : 0 < N * z / √(N * v) := by positivity
  have hY2 : (N * z / √(N * v)) ^ 2 = N * z ^ 2 / v := by
    rw [div_pow, hs2]; field_simp
  have hgap : (N * z / √(N * v)) ^ 2 - √u ^ 2 = u * (e * z / (3 * v)) := by
    rw [hY2, ha2, hu]; field_simp; ring
  have hgap0 : 0 ≤ u * (e * z / (3 * v)) := by positivity
  have hle : √u ≤ N * z / √(N * v) := by
    apply le_of_sq_le_sq _ hY.le
    linarith
  refine ⟨hle, ?_⟩
  have h₁ : (N * z / √(N * v) - √u) * (N * z / √(N * v)) ≤ u * (e * z / (3 * v)) := by
    rw [← hgap]
    linarith only [mul_nonneg (sub_nonneg.mpr hle) ha.le]
  have h₂ : N * z * (√(N * v) * (N * z / √(N * v) - √u)) ≤ N * z * (e / 3 * u) := by
    have e₁ : N * z * (√(N * v) * (N * z / √(N * v) - √u)) =
        N * v * ((N * z / √(N * v) - √u) * (N * z / √(N * v))) := by
      have : N * v * (N * z / √(N * v)) = N * z * √(N * v) := by
        rw [mul_div_assoc', div_eq_iff hs.ne', mul_assoc (N * z), ← sq, hs2]
        ring
      linear_combination -(N * z / √(N * v) - √u) * this
    rw [e₁]
    refine (mul_le_mul_of_nonneg_left h₁ hNv.le).trans_eq ?_
    field_simp
  exact le_of_mul_le_mul_left h₂ (by positivity)

/-- For `k < n`, `0 < K < p < 1` and `(n + 1/3) * K = k + 2/3 + μ` with `μ ≥ 0`, an error bound if
the lower tail at `K` is at most one half. -/
lemma err_right_le {n k : ℕ} (hkn : k < n) {K μ : ℝ} (hK : K ∈ Ioo (0 : ℝ) 1)
    (hKμ : (n + 1 / 3) * K = k + 2 / 3 + μ) (hμ : 0 ≤ μ)
    (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2) {p : ℝ} (hp : p ∈ Ioo K 1) :
    err n k p ≤ √(n * (p * (1 - p))) *
      (Psi (((n + 1 / 3) * (p - K) + ((2 - p) / 3 + μ)) / √(n * (p * (1 - p)))) -
        Psi ((n + 1 / 3) * (p - K) / √((n + 1 / 3) * (p * (1 - p))))) + max 0 (2 * p - 1) / 4 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : (0 : ℝ) < n + 1 / 3 := by linarith
  have hz : 0 < p - K := sub_pos.mpr hp.1
  have hp0 : 0 < p := hK.1.trans hp.1
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp.2)
  have hσ : 0 < √(n * (p * (1 - p))) := sqrt_pos.mpr (mul_pos hn hv)
  have hσ' : √(n * (p * (1 - p))) ≤ √((n + 1 / 3) * (p * (1 - p))) :=
    sqrt_le_sqrt (by linarith only [hv])
  have ht := tail_le_gaussian hkn hK hN hF (fun x _ ↦ by rw [hKμ]; linarith) hp
  have hkl := kl_lower hK.1 hp.1.le hp.2
  have hden := kl_den_pos hK.1 hp.1.le hp.2
  set v := p * (1 - p) with hvdef
  set z := p - K with hzdef
  set N : ℝ := n + 1 / 3 with hNdef
  have hx : ((k : ℝ) - n * p) / √(n * v) = -((N * z + ((2 - p) / 3 + μ)) / √(n * v)) := by
    rw [← neg_div]
    congr 1
    have : N * z = N * p - (k + 2 / 3 + μ) := by rw [hzdef, mul_sub, hKμ]
    rw [this, hNdef]
    ring
  have h₁ : err n k p ≤ √(n * v) * (Psi ((N * z + ((2 - p) / 3 + μ)) / √(n * v)) -
      Psi (√(2 * N * kl K p))) := by
    apply mul_le_mul_of_nonneg_left _ hσ.le
    rw [← hvdef, hx, Psi_neg]
    have h₂ := mul_le_mul_of_nonneg_left ht sqrt_two_pi_pos.le
    have h₃ : √(2 * π) * cdf (gaussianReal 0 1) (-√(2 * N * kl K p)) =
        √(2 * π) - Psi (√(2 * N * kl K p)) := Psi_neg _
    rw [h₃] at h₂
    linarith
  refine h₁.trans ?_
  rcases le_total p (1 / 2) with h | h
  · rw [max_eq_left (by linarith), zero_div, add_zero]
    apply mul_le_mul_of_nonneg_left _ hσ.le
    apply sub_le_sub_left
    apply Psi_mono
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, sq_sqrt (by positivity)]
    calc (N * z) ^ 2 / (N * v) = 2 * N * (3 * z ^ 2 / (2 * (3 * v))) := by field_simp
      _ ≤ 2 * N * (3 * z ^ 2 / (2 * (3 * v - (1 - 2 * p) * z))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_left (by positivity) (by linarith)
          linarith only [mul_nonneg (show 0 ≤ 1 - 2 * p by linarith) hz.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hkl (by positivity)
  · rw [max_eq_right (by linarith)]
    have he : 0 ≤ 2 * p - 1 := by linarith
    obtain ⟨g₁, g₂⟩ := right_gap hN hv hz he
    set u := 3 * N * z ^ 2 / (3 * v + (2 * p - 1) * z) with hu
    have hu0 : 0 ≤ u := by positivity
    have h₂ : √u ≤ √(2 * N * kl K p) := by
      apply sqrt_le_sqrt
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hkl (by positivity : 0 ≤ 2 * N))
      rw [hu, show 3 * v - (1 - 2 * p) * z = 3 * v + (2 * p - 1) * z by ring]
      field_simp
    have h₃ := Psi_mono h₂
    have h₄ := Psi_sub_le_mul (sqrt_nonneg u) g₁
    rw [sq_sqrt hu0] at h₄
    have h₅ : √(n * v) * (Psi (N * z / √(N * v)) - Psi √u) ≤ (2 * p - 1) / 4 := by
      calc _ ≤ √(n * v) * ((N * z / √(N * v) - √u) * exp (-(u / 2))) :=
            mul_le_mul_of_nonneg_left h₄ hσ.le
        _ ≤ √(N * v) * ((N * z / √(N * v) - √u) * exp (-(u / 2))) :=
            mul_le_mul_of_nonneg_right hσ' (mul_nonneg (sub_nonneg.mpr g₁) (exp_pos _).le)
        _ = √(N * v) * (N * z / √(N * v) - √u) * exp (-(u / 2)) := by ring
        _ ≤ (2 * p - 1) / 3 * u * exp (-(u / 2)) :=
            mul_le_mul_of_nonneg_right g₂ (exp_pos _).le
        _ = (2 * p - 1) / 3 * (u * exp (-(u / 2))) := by ring
        _ ≤ (2 * p - 1) / 3 * (3 / 4) :=
            mul_le_mul_of_nonneg_left mul_exp_neg_half_le (by linarith)
        _ = _ := by ring
    have h₆ := mul_le_mul_of_nonneg_left h₃ hσ.le
    linarith only [h₅, h₆]

/-- A lower bound for the cubic term minus the fifth-degree term when `n > 0`, `0 < w ≤ n / 4`,
`A > 0`, `A² ≤ X * w`, `1/6 - X/40 ≥ 0` and `0 ≤ a ≤ A`. -/
private lemma cubic_gain {n w A X a : ℝ} (hn : 0 < n) (hw0 : 0 < w) (hw4 : w ≤ n / 4) (hA : 0 < A)
    (hX : A ^ 2 ≤ X * w) (hX0 : 0 ≤ 1 / 6 - X / 40) (ha : 0 ≤ a) (haA : a ≤ A) :
    a ^ 3 * (1 / 6 - X / 40) * 4 / n ≤ A ^ 3 / (6 * w) - A ^ 5 / (40 * w ^ 2) := by
  have e₁ : A ^ 5 / (40 * w ^ 2) ≤ A ^ 3 / w * (X / 40) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hX (show 0 ≤ A ^ 3 * w by positivity)]
  have e₂ : a ^ 3 * 4 / n ≤ A ^ 3 / w := by
    rw [div_le_div_iff₀ hn hw0]
    have := pow_le_pow_left₀ ha haA 3
    linarith only [mul_le_mul_of_nonneg_left hw4 (pow_nonneg ha 3),
      mul_le_mul_of_nonneg_right this hn.le]
  calc _ = a ^ 3 * 4 / n * (1 / 6 - X / 40) := by ring
    _ ≤ A ^ 3 / w * (1 / 6 - X / 40) := mul_le_mul_of_nonneg_right e₂ hX0
    _ = A ^ 3 / (6 * w) - A ^ 3 / w * (X / 40) := by ring
    _ ≤ _ := by linarith

/-- For `k < n` and `0 < K < p < 1`, the target holds if the lower tail at `K` is at most one half,
`(n + 1/3) * K = k + 2/3 + μ` and `0 ≤ μ ≤ min (1 / (16 * n)) (1/48)`. -/
lemma err_right_small {n k : ℕ} (hkn : k < n) {K μ : ℝ} (hK : K ∈ Ioo (0 : ℝ) 1)
    (hKμ : (n + 1 / 3) * K = k + 2 / 3 + μ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1 / (16 * n))
    (hμ2 : μ ≤ 1 / 48)
    (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2) {p : ℝ} (hp : p ∈ Ioo K 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hz : 0 < p - K := sub_pos.mpr hp.1
  have hp0 : 0 < p := hK.1.trans hp.1
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hv : 0 < p * (1 - p) := mul_pos hp0 hq
  have hv4 : p * (1 - p) ≤ 1 / 4 := by linarith only [sq_nonneg (p - 1 / 2)]
  have hA : 1 / 3 ≤ (2 - p) / 3 + μ := by linarith [hp.2]
  have hζ : 0 ≤ ((n : ℝ) + 1 / 3) * (p - K) := by positivity
  have h₁ := err_right_le hkn hK hKμ hμ hF hp
  have h₂ := window_le_poly hn0 hv hv4 hA le_rfl hζ
  have h₃ := window_le hn0 hv hv4 hA hζ
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- `n p (1 - p) ≥ A (1 - p)`
  have hw : ((2 - p) / 3 + μ) * (1 - p) ≤ n * (p * (1 - p)) := by
    have : (2 - p) / 3 + μ ≤ n * p := by
      have : ((n : ℝ) + 1 / 3) * (p - K) = n * p + p / 3 - (k + 2 / 3 + μ) := by
        rw [mul_sub, hKμ]; ring
      linarith only [hKμ, hζ]
    calc _ ≤ n * p * (1 - p) := mul_le_mul_of_nonneg_right this hq.le
      _ = _ := by ring
  have hw4 : n * (p * (1 - p)) ≤ n / 4 := by
    have := mul_le_mul_of_nonneg_left hv4 hn.le
    linarith only [this]
  have hw0 : 0 < n * (p * (1 - p)) := mul_pos hn hv
  have e₀ (A w : ℝ) : A + 0 / (6 * n) - (A ^ 3 + 3 * A ^ 2 * 0 + 3 * A * 0 ^ 2) / (6 * w) +
      (0 + A) ^ 5 / (40 * w ^ 2) = A - (A ^ 3 / (6 * w) - A ^ 5 / (40 * w ^ 2)) := by ring
  rw [e₀] at h₂
  have hμn : μ ≤ 1 / 16 / n := by rw [div_div]; exact hμ1
  have hA2 : 2 / 3 - p / 3 + μ = (2 - p) / 3 + μ := by ring
  rcases le_total p (1 / 2) with h | h
  · rw [max_eq_left (by linarith only [h])] at h₁
    have hX : ((2 - p) / 3 + μ) ^ 2 ≤ 9 / 8 * (n * (p * (1 - p))) := by
      have : ((2 - p) / 3 + μ) ≤ 9 / 8 * (1 - p) := by linarith only [hμ2, h]
      calc _ = ((2 - p) / 3 + μ) * ((2 - p) / 3 + μ) := sq _
        _ ≤ ((2 - p) / 3 + μ) * (9 / 8 * (1 - p)) :=
            mul_le_mul_of_nonneg_left this (by linarith only [hμ, hq])
        _ ≤ _ := by linarith only [hw]
    have g := cubic_gain hn hw0 hw4 (by linarith only [hμ, hq]) hX (by norm_num) (a := 1 / 2)
      (by norm_num)
      (by linarith only [hμ, h])
    have g' : 1 / 16 / (n : ℝ) ≤ (1 / 2 : ℝ) ^ 3 * (1 / 6 - 9 / 8 / 40) * 4 / n :=
      div_le_div_of_nonneg_right (by norm_num) hn.le
    linarith only [target_ge p, h₁, h₂, hμn, g, g']
  · rw [max_eq_right (by linarith only [h])] at h₁
    have ht := target_ge_half p
    rcases le_total p (5 / 8) with h' | h'
    · have hX : ((2 - p) / 3 + μ) ^ 2 ≤ 3 / 2 * (n * (p * (1 - p))) := by
        have : ((2 - p) / 3 + μ) ≤ 3 / 2 * (1 - p) := by linarith only [hμ2, h']
        calc _ = ((2 - p) / 3 + μ) * ((2 - p) / 3 + μ) := sq _
          _ ≤ ((2 - p) / 3 + μ) * (3 / 2 * (1 - p)) :=
              mul_le_mul_of_nonneg_left this (by linarith only [hμ, hq])
          _ ≤ _ := by linarith only [hw]
      have g := cubic_gain hn hw0 hw4 (by linarith only [hμ, hq]) hX (by norm_num) (a := 11 / 24)
        (by norm_num)
        (by linarith only [hμ, h'])
      have g' : 99 / 125 * (1 / 16 / (n : ℝ)) ≤
          (11 / 24 : ℝ) ^ 3 * (1 / 6 - 3 / 2 / 40) * 4 / n := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by norm_num) hn.le
      have hs := sq_nonneg (2 * p - 1 - 1 / 12)
      linarith only [hμ2, hp0, h₁, h₂, hμn, ht, g, g', hs]
    · have hs := mul_nonneg (show 0 ≤ p - 5 / 8 by linarith only [h'])
        (show 0 ≤ p - 1 / 2 by linarith only [h])
      linarith only [hμ2, h₁, h₃, ht, h', hs]

/-- The target holds for `1/2 ≤ k / n ≤ p < 1`, `0 < k < n`. -/
lemma err_right_of_half_le {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ}
    (hκ : κ = (k : ℝ) / n)
    (h : 1 / 2 ≤ κ) {p : ℝ} (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hp0 : 0 < p := by linarith [hp.1]
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp.2)
  have hσ : 0 < √(n * (p * (1 - p))) := sqrt_pos.mpr (mul_pos hn hv)
  have hb0 := bmass_pos hkn.le ⟨(by linarith : 0 < κ), hκ1⟩
  have hanch := anchor_right hk hkn hκ h
  have ht := target_ge_half p
  have he : 0 ≤ 2 * p - 1 := by linarith [hp.1]
  have h2n : 1 / (2 * n : ℝ) * n = 1 / 2 := by field_simp
  rcases le_or_gt (n * (p - κ)) (1 / 2) with hθ | hθ
  · -- just right of `κ`
    have hg := tail_growth_linear hk hkn hκ (z := p - κ) (by linarith [hp.1]) (by linarith)
      (by linarith [hp.2])
    rw [add_sub_cancel] at hg
    have hb := central_mass_le_one hk hkn hκ
    have hσκ : √(n * (p * (1 - p))) ≤ √(n * (κ * (1 - κ))) := by
      apply sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ hn.le
      linarith only [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ κ + p - 1 by linarith [hp.1])]
    have hx : ((k : ℝ) - n * p) / √(n * (p * (1 - p))) =
        -(n * (p - κ) / √(n * (p * (1 - p)))) := by
      rw [hk']; ring
    have hθ0 : 0 ≤ n * (p - κ) := mul_nonneg hn.le (sub_nonneg.mpr hp.1)
    have h₁ := Psi_le_linear (div_nonneg hθ0 hσ.le)
    have h₂ : √(n * (p * (1 - p))) * (√(2 * π) * bmass n k κ) ≤ 1 := by
      refine le_trans ?_ hb
      calc _ = √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hσκ sqrt_two_pi_pos.le) hb0.le
    have h₃ : 1 - binomTail n (k + 1) p ≤ 1 / 2 + (1 / 2 - n * (p - κ)) * bmass n k κ := by
      linarith
    have h₄ : err n k p ≤ √(n * (p * (1 - p))) * (√(2 * π) *
        ((1 / 2 - n * (p - κ)) * bmass n k κ) + n * (p - κ) / √(n * (p * (1 - p)))) := by
      apply mul_le_mul_of_nonneg_left _ hσ.le
      rw [hx, Psi_neg]
      have := mul_le_mul_of_nonneg_left h₃ sqrt_two_pi_pos.le
      linarith only [h₁, this]
    have h₅ : √(n * (p * (1 - p))) * (√(2 * π) *
        ((1 / 2 - n * (p - κ)) * bmass n k κ) + n * (p - κ) / √(n * (p * (1 - p)))) =
        (1 / 2 - n * (p - κ)) * (√(n * (p * (1 - p))) * (√(2 * π) * bmass n k κ)) +
          n * (p - κ) := by
      rw [mul_add, mul_div_cancel₀ _ hσ.ne']
      ring
    rw [h₅] at h₄
    have h₆ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hθ)
    linarith only [sq_nonneg (2 * p - 1), ht, h₄, h₆]
  · -- further right: the entropic comparison based at `(k + 1/2) / n`
    obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = κ + 1 / (2 * n) := ⟨_, rfl⟩
    have hnKb : n * Kb = k + 1 / 2 := by rw [hKb, hk']; field_simp
    have hKb1 : Kb < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hn.le
      linarith
    have h2n0 : 0 < 1 / (2 * n : ℝ) := by positivity
    have hKb0 : 1 / 2 < Kb := by linarith
    have hpKb : Kb < p := by
      have : n * Kb < n * p := by rw [hnKb, hk']; linarith
      exact lt_of_mul_lt_mul_left this hn.le
    have hF : 1 - binomTail n (k + 1) Kb ≤ 1 / 2 := by
      have hg := tail_growth_linear hk hkn hκ (z := 1 / (2 * n)) h2n0.le (by linarith)
        (by rw [← hKb]; exact hKb1)
      rw [← hKb, mul_right_comm, mul_comm (n : ℝ) (1 / (2 * n)), h2n] at hg
      linarith
    have ht' := tail_le_gaussian hkn ⟨by linarith, hKb1⟩ hn hF
      (fun x hx ↦ by rw [hnKb]; linarith only [hx.1, h, hKb, h2n0]) ⟨hpKb, hp.2⟩
    have hkl := kl_lower (by linarith : 0 < Kb) hpKb.le hp.2
    have hz : 0 < p - Kb := sub_pos.mpr hpKb
    obtain ⟨g₁, g₂⟩ := right_gap hn hv hz he
    set v := p * (1 - p) with hvdef
    set z := p - Kb with hzdef
    set u := 3 * n * z ^ 2 / (3 * v + (2 * p - 1) * z) with hu
    have hu0 : 0 ≤ u := by positivity
    have h₂ : √u ≤ √(2 * n * kl Kb p) := by
      apply sqrt_le_sqrt
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hkl (by positivity : 0 ≤ 2 * (n : ℝ)))
      rw [hu, show 3 * v - (1 - 2 * p) * z = 3 * v + (2 * p - 1) * z by ring]
      field_simp
    have hx : ((k : ℝ) - n * p) / √(n * v) = -((n * z + 1 / 2) / √(n * v)) := by
      rw [← neg_div]
      congr 1
      rw [hzdef, mul_sub, hnKb]
      ring
    have h₁ : err n k p ≤ √(n * v) * (Psi ((n * z + 1 / 2) / √(n * v)) - Psi √u) := by
      apply mul_le_mul_of_nonneg_left _ hσ.le
      rw [← hvdef, hx, Psi_neg]
      have h₃ := mul_le_mul_of_nonneg_left ht' sqrt_two_pi_pos.le
      have h₄ : √(2 * π) * cdf (gaussianReal 0 1) (-√(2 * n * kl Kb p)) =
          √(2 * π) - Psi (√(2 * n * kl Kb p)) := Psi_neg _
      rw [h₄] at h₃
      linarith only [Psi_mono h₂, h₃]
    have hY : √u ≤ (n * z + 1 / 2) / √(n * v) :=
      g₁.trans (div_le_div_of_nonneg_right (by linarith) hσ.le)
    have h₃ := Psi_sub_le_mul (sqrt_nonneg u) hY
    rw [sq_sqrt hu0] at h₃
    have h₄ : √(n * v) * ((n * z + 1 / 2) / √(n * v) - √u) ≤ 1 / 2 + (2 * p - 1) / 3 * u := by
      have e₁ : √(n * v) * ((n * z + 1 / 2) / √(n * v) - √u) =
          √(n * v) * (n * z / √(n * v) - √u) + 1 / 2 := by
        field_simp
        ring
      rw [e₁]
      linarith only [g₂]
    have h₅ : err n k p ≤ (1 / 2 + (2 * p - 1) / 3 * u) * exp (-(u / 2)) := by
      refine h₁.trans ((mul_le_mul_of_nonneg_left h₃ hσ.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₄ (exp_pos _).le
    refine h₅.trans (le_trans ?_ ht)
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have h₆ := Real.add_one_le_exp (u / 2)
    have h₇ : 1 / 2 + (2 * p - 1) / 3 * u ≤
        1027 / 2000 * (1 + (2 * p - 1) ^ 2) * (u / 2 + 1) := by
      nlinarith only [mul_nonneg hu0 (sq_nonneg (2 * p - 1 - 2 / 3)), hσ, g₁, g₂]
    exact h₇.trans (mul_le_mul_of_nonneg_left h₆ (by positivity))

/-- For `n ≥ 7`, `k < n`, `1/2 ≤ p < 1` and `0 < K ≤ 37/100`, the target holds if the lower tail at
`K` is at most one half, `(n + 1/3) * K = k + 2/3 + μ` and `0 ≤ μ ≤ 7/100`. -/
lemma err_right_ge_half {n k : ℕ} (hkn : k < n) (hn7 : 7 ≤ n) {K μ : ℝ} (hK : 0 < K)
    (hK1 : K ≤ 37 / 100) (hKμ : (n + 1 / 3) * K = k + 2 / 3 + μ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 7 / 100)
    (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2) {p : ℝ} (hp : p ∈ Ico (1 / 2) 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn7' : (7 : ℝ) ≤ n := by exact_mod_cast hn7
  have hv : 0 < p * (1 - p) := mul_pos (by linarith [hp.1]) (sub_pos.mpr hp.2)
  have hv4 : p * (1 - p) ≤ 1 / 4 := by linarith only [sq_nonneg (p - 1 / 2)]
  have h₁ := err_right_le hkn ⟨hK, by linarith⟩ hKμ hμ hF (p := p) ⟨by linarith [hp.1], hp.2⟩
  have hu : 13 / 100 ≤ p - K := by linarith [hp.1]
  have h₂ := window_le_decay (n := n) (by omega) hv hv4 (A := (2 - p) / 3 + μ)
    (by linarith [hp.2]) (u := p - K) (by linarith)
  rw [max_eq_right (by linarith [hp.1])] at h₁
  have ht := target_ge_half p
  have hb : ((n : ℝ) + 1 / 3) / (6 * n) ≤ 11 / 63 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hn7']
  set H := √(n * (p * (1 - p))) * (Psi (((n + 1 / 3) * (p - K) + ((2 - p) / 3 + μ)) /
    √(n * (p * (1 - p)))) - Psi ((n + 1 / 3) * (p - K) / √((n + 1 / 3) * (p * (1 - p)))))
  have hH : H ≤ 12 / 25 := by
    by_contra hcon
    have h₃ := not_le.mp hcon
    have h₄ : 44 / 3 * (p - K) ^ 2 ≤ 2 * (n + 1 / 3) * (p - K) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hn7']) (sq_nonneg _)
    have h₅ : 12 / 25 * (1 + 44 / 3 * (p - K) ^ 2) ≤ H * (1 + 2 * (n + 1 / 3) * (p - K) ^ 2) :=
      mul_le_mul h₃.le (by linarith only [h₄]) (by positivity) (by linarith only [hcon])
    have h₆ : ((n : ℝ) + 1 / 3) / (6 * n) * (p - K) ≤ 11 / 63 * (p - K) :=
      mul_le_mul_of_nonneg_right hb (by linarith only [hu])
    nlinarith only [hp.1, hK1, hμ1, hb, h₂, hcon, h₄]
  linarith only [sq_nonneg (2 * p - 1 - 1 / 4), hv4, ht, h₁, hH]

/-- For `n ≥ 7`, `k < n`, `0 < K ≤ 27/100` and `K < p < 1`, the target holds if the lower tail at
`K` is at most one half, `(n + 1/3) * K = k + 2/3 + μ`, `0 ≤ μ ≤ 7/100`, and
`μ ≤ 8/5 * (4188/10000 - K)² - 39/1000 * (4188/10000 - K) - 1/1000`. -/
lemma err_right_quad {n k : ℕ} (hkn : k < n) (hn7 : 7 ≤ n) {K μ : ℝ} (hK : 0 < K)
    (hK1 : K ≤ 27 / 100) (hKμ : (n + 1 / 3) * K = k + 2 / 3 + μ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 7 / 100)
    (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2)
    (hq : μ ≤ 8 / 5 * (4188 / 10000 - K) ^ 2 - 39 / 1000 * (4188 / 10000 - K) - 1 / 1000)
    {p : ℝ} (hp : p ∈ Ioo K 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  rcases le_total (1 / 2) p with h | h
  · exact err_right_ge_half hkn hn7 hK (by linarith) hKμ hμ hμ1 hF ⟨h, hp.2⟩
  have hn7' : (7 : ℝ) ≤ n := by exact_mod_cast hn7
  have hv : 0 < p * (1 - p) := mul_pos (hK.trans hp.1) (sub_pos.mpr hp.2)
  have hv4 : p * (1 - p) ≤ 1 / 4 := by linarith only [sq_nonneg (p - 1 / 2)]
  have h₁ := err_right_le hkn ⟨hK, by linarith⟩ hKμ hμ hF hp
  have hu : 0 < p - K := sub_pos.mpr hp.1
  have h₂ := window_le_decay (n := n) (by omega) hv hv4 (A := (2 - p) / 3 + μ)
    (by linarith [hp.2]) (u := p - K) hu.le
  rw [max_eq_left (by linarith only [h]), zero_div, add_zero] at h₁
  have hb : ((n : ℝ) + 1 / 3) / (6 * n) ≤ 11 / 63 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hn7']
  have h₆ : ((n : ℝ) + 1 / 3) / (6 * n) * (p - K) ≤ 11 / 63 * (p - K) :=
    mul_le_mul_of_nonneg_right hb hu.le
  have h₄ : 44 / 3 * (p - K) ^ 2 ≤ 2 * (n + 1 / 3) * (p - K) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hn7']) (sq_nonneg _)
  have hden : 0 < 1 + 2 * (n + 1 / 3 : ℝ) * (p - K) ^ 2 := by positivity
  refine h₁.trans (le_of_mul_le_mul_right (h₂.trans ?_) hden)
  -- a lower bound `T₀ ≥ 1/2` of the target
  have key (T₀ : ℝ) (hT₀ : T₀ ≤ cE * (1 - 2 * (p * (1 - p)))) (hT₁ : 1 / 2 ≤ T₀)
      (h₇ : (2 - p) / 3 + μ + 11 / 63 * (p - K) ≤ T₀ + 22 / 3 * (p - K) ^ 2) :
      (2 - p) / 3 + μ + ((n : ℝ) + 1 / 3) / (6 * n) * (p - K) ≤
        cE * (1 - 2 * (p * (1 - p))) * (1 + 2 * (n + 1 / 3) * (p - K) ^ 2) := by
    have h₈ : T₀ * (1 + 44 / 3 * (p - K) ^ 2) ≤
        cE * (1 - 2 * (p * (1 - p))) * (1 + 2 * (n + 1 / 3) * (p - K) ^ 2) :=
      mul_le_mul hT₀ (by linarith only [h₄]) (by positivity) (by linarith only [hT₀, hT₁])
    have h₉ := mul_le_mul_of_nonneg_right hT₁ (show 0 ≤ 44 / 3 * (p - K) ^ 2 by positivity)
    linarith only [h₆, h₇, h₈, h₉]
  rcases le_total p (4188 / 10000) with h' | h'
  · refine key _ (target_ge_parabola h') ?_ ?_
    · have := mul_nonneg (show (0 : ℝ) ≤ 2054 / 1000 by norm_num) (sq_nonneg (4188 / 10000 - p))
      linarith only [hK, hv4, hu]
    · -- a quadratic inequality in `p - K`
      obtain ⟨u, hu'⟩ : ∃ u, u = p - K := ⟨_, rfl⟩
      obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 4188 / 10000 - K := ⟨_, rfl⟩
      have e₁ : 4188 / 10000 - p = Δ - u := by rw [hu', hΔ]; ring
      rw [← hΔ] at hq
      rw [e₁, ← hu']
      have hΔ0 : 0 ≤ Δ := by linarith only [hK1, hΔ]
      have s₁ := sq_nonneg (u - (3081 / 14081 * Δ + 2750 / 295701))
      have s₂ := sq_nonneg Δ
      linarith only [hK1, hμ, hq, hΔ, s₁]
  · refine key _ (target_ge p) (by linarith only [h]) ?_
    have h₈ : 0 ≤ (p - K) * (p - K - 14 / 100) := mul_nonneg hu.le (by linarith only [hK1, h'])
    linarith only [hK1, hμ1, h', h₈]

/-! ### The error just right of `k / n` -/

/-- For `0 < k < n`, `κ = k / n ≤ 1/2`, `p = κ + θ / n`, `0 ≤ θ ≤ 3/4` and `n * p * (1 - p) ≥ 1/2`,
an error bound assuming the lower tail at `κ` is at most `1/2 + c₀ * bmass n k κ`. -/
lemma err_window {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ c₀ : ℝ} (hκ : κ = (k : ℝ) / n)
    (hκ2 : κ ≤ 1 / 2)
    (hanchor : 1 - binomTail n (k + 1) κ ≤ 1 / 2 + c₀ * bmass n k κ)
    {θ p : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 3 / 4) (hp : p = κ + θ / n)
    (hσ1 : 1 / 2 ≤ n * (p * (1 - p))) :
    err n k p ≤ √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ *
      (c₀ - (θ + θ ^ 2 / n / (2 * (1 - κ)) - θ ^ 3 / n / (6 * (κ * (1 - κ))))) +
        (θ - 2 / 3 * θ ^ 3 / n + 2 / 5 * θ ^ 5 / n ^ 2) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hq : 0 < 1 - κ := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hnz : n * (θ / n) = θ := by field_simp
  have hz : 0 ≤ θ / n := by positivity
  have hz1 : κ + θ / n < 1 := by
    have : θ / n ≤ 3 / 4 / 2 := div_le_div₀ (by norm_num) hθ1 (by norm_num) hn2
    linarith
  have hg := tail_growth hk hkn hκ hκ2 hz (by rw [hnz]; exact hθ1) hz1
  have e₁ : n * (θ / n) + n * (θ / n) ^ 2 / (2 * (1 - κ)) -
      n ^ 2 * (θ / n) ^ 3 / (6 * (κ * (1 - κ))) =
      θ + θ ^ 2 / n / (2 * (1 - κ)) - θ ^ 3 / n / (6 * (κ * (1 - κ))) := by
    field_simp
  rw [e₁, ← hp] at hg
  have hσ : 0 < √(n * (p * (1 - p))) := sqrt_pos.mpr (by linarith)
  have hσ4 : n * (p * (1 - p)) ≤ n / 4 := by
    linarith only [mul_nonneg hn.le (sq_nonneg (p - 1 / 2))]
  have hnorm := window_normal hn hσ1 hσ4 hθ hθ1
  have hx : ((k : ℝ) - n * p) / √(n * (p * (1 - p))) = -(θ / √(n * (p * (1 - p)))) := by
    rw [← neg_div]
    congr 1
    rw [hk', hp, mul_add, hnz]
    ring
  rw [Psi_zero] at hnorm
  set A := θ + θ ^ 2 / n / (2 * (1 - κ)) - θ ^ 3 / n / (6 * (κ * (1 - κ)))
  have h₁ : √(2 * π) * (1 - binomTail n (k + 1) p) ≤
      √(2 * π) * (1 / 2 + bmass n k κ * (c₀ - A)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hanchor, hg]) sqrt_two_pi_pos.le
  have h₂ : err n k p ≤ √(n * (p * (1 - p))) * (√(2 * π) * (bmass n k κ * (c₀ - A)) +
      (Psi (θ / √(n * (p * (1 - p)))) - √(2 * π) / 2)) := by
    rw [err, hx, Psi_neg]
    apply mul_le_mul_of_nonneg_left _ hσ.le
    linarith only [h₁]
  refine h₂.trans ?_
  rw [mul_add]
  apply add_le_add (le_of_eq (by ring)) hnorm

/-- For `0 < k < n`, `κ = k / n` and `0 < p < 1`, an upper bound for
`√(2 π n p (1 - p)) * bmass n k κ`. -/
lemma window_mass_le {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ p : ℝ} (hκ : κ = (k : ℝ) / n)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ ≤
      exp (1 / (12 * n) - 1 / (12 * k + 1) - 1 / (12 * (n - k) + 1)) *
        ((1 + p * (1 - p) / (κ * (1 - κ))) / 2) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hvκ : 0 < κ * (1 - κ) := mul_pos hκ0 (by linarith)
  have hv : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have h₁ := central_mass_le hk hkn hκ
  have h₂ : √(p * (1 - p) / (κ * (1 - κ))) ≤ (1 + p * (1 - p) / (κ * (1 - κ))) / 2 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [sq_nonneg (p * (1 - p) / (κ * (1 - κ)) - 1)]
  have e₁ : √(n * (p * (1 - p))) = √(n * (κ * (1 - κ))) * √(p * (1 - p) / (κ * (1 - κ))) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hb0 := bmass_pos hkn.le ⟨hκ0, hκ1⟩
  calc _ = √(2 * π) * √(n * (κ * (1 - κ))) * bmass n k κ * √(p * (1 - p) / (κ * (1 - κ))) := by
        rw [e₁]; ring
    _ ≤ _ := mul_le_mul h₁ h₂ (sqrt_nonneg _) (exp_pos _).le

/-- For `0 < k < n`, `κ = k / n ≤ 1/2` and `0 ≤ θ ≤ 3/4`, the lower tail at `κ + θ / n` is at most
one half if the lower tail at `κ` is at most `1/2 + c₀ * bmass n k κ` and the stated cubic is at
least `c₀`. -/
lemma window_end {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ θ c₀ : ℝ} (hκ : κ = (k : ℝ) / n)
    (hκ2 : κ ≤ 1 / 2) (hanchor : 1 - binomTail n (k + 1) κ ≤ 1 / 2 + c₀ * bmass n k κ)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 3 / 4)
    (h : c₀ ≤ θ + θ ^ 2 / n / (2 * (1 - κ)) - θ ^ 3 / n / (6 * (κ * (1 - κ)))) :
    1 - binomTail n (k + 1) (κ + θ / n) ≤ 1 / 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hnz : n * (θ / n) = θ := by field_simp
  have hz1 : κ + θ / n < 1 := by
    have : θ / n ≤ 3 / 4 / 2 := div_le_div₀ (by norm_num) hθ1 (by norm_num) hn2
    linarith
  have hg := tail_growth hk hkn hκ hκ2 (z := θ / n) (by positivity) (by rw [hnz]; exact hθ1) hz1
  have e₁ : n * (θ / n) + n * (θ / n) ^ 2 / (2 * (1 - κ)) -
      n ^ 2 * (θ / n) ^ 3 / (6 * (κ * (1 - κ))) =
      θ + θ ^ 2 / n / (2 * (1 - κ)) - θ ^ 3 / n / (6 * (κ * (1 - κ))) := by
    have : (0 : ℝ) < 1 - κ := by linarith
    field_simp
  rw [e₁] at hg
  have hb0 := bmass_nonneg (n := n) (k := k) (u := κ) ⟨hκ0.le, by linarith⟩
  have := mul_le_mul_of_nonneg_left h hb0
  linarith

end BerryEsseenWanted.SchulzBernoulliOptimum.Internal

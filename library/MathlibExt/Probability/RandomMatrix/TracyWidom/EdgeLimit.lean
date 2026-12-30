/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeSystem
public import MathlibExt.Probability.RandomMatrix.TracyWidom.PainleveTwo

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeEstimates
import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeNormalization
import MathlibExt.Probability.RandomMatrix.TracyWidom.OdeLimits

/-!
# The limit of the scaled edge system

## Main results

* `tendsto_largestEigCdf_edge` : the limit law of the largest eigenvalue of `c₁ c₁ᵀ + ⋯ + c_p c_pᵀ`,
  for independent standard Gaussian vectors `cⱼ` in `ℝⁿ`, when `p` is even, `n` is odd and `n > p`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

/-- The vector field of the scaled edge system: for the parameters
`(ε, δ, 1 / (1 + δ s), 1 / √(1 + δ s))`, the time `s` and the state `(q, p, u, K, F)`, its
components are the right-hand sides of the equations for `q`, `p`, `u`, `K` and `F` in
`EdgeSolution`. -/
private def edgeField (w : (ℝ × ℝ × ℝ × ℝ) × ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((w.2.2.2.1 - w.1.1 * w.2.1 * w.2.2.1 / 2) * w.1.2.2.1 - w.1.1 * w.2.2.1 ^ 3 / 2,
    (w.2.1 * w.2.2.1 + w.1.1 * w.2.1 * w.2.2.2.1 / 2) * w.1.2.2.1 + 2 * w.2.2.1 ^ 3
      + 3 / 2 * w.1.1 * w.2.2.2.1 * w.2.2.1 ^ 2 + w.1.2.1 * w.2.2.2.2.1 * w.2.2.1,
    -(w.2.2.1 ^ 2 + w.1.1 * w.2.2.2.1 * w.2.2.1 + w.1.2.1 * w.2.2.2.2.1) * w.1.2.2.1,
    (w.2.2.1 + w.1.1 * w.2.2.2.1 - w.2.2.1 * w.2.2.2.2.2.1 ^ 2) * w.1.2.2.2 / 2
      + w.1.1 * w.2.2.1 ^ 2 * w.2.2.2.2.2.1 / 2,
    (w.2.2.2.2.1 + w.2.2.2.2.2.1 * w.2.2.1 * w.1.2.2.2) * w.2.2.2.2.2.2 / 2)

private lemma locallyLipschitz_edgeField : LocallyLipschitz edgeField := by
  have h : ContDiff ℝ 1 edgeField := by unfold edgeField; fun_prop
  exact h.locallyLipschitz

/-- The parameters `(ε, δ, 1 / (1 + δ s), 1 / √(1 + δ s))` of `edgeField` at the time `s`. -/
private def edgePar (ε δ s : ℝ) : ℝ × ℝ × ℝ × ℝ := (ε, δ, 1 / (1 + δ * s), 1 / √(1 + δ * s))

/-- The parameters `(0, 0, 1, 1)`, the values of `edgePar` for `ε = δ = 0`. -/
private def edgePar0 : ℝ × ℝ × ℝ × ℝ := (0, 0, 1, 1)

private lemma EdgeSolution.vec {ε δ : ℝ} {q p u K F G : ℝ → ℝ} {Ki : ℝ}
    (E : EdgeSolution ε δ q p u K F G Ki) {s : ℝ}
    (hs : 0 < 1 + δ * s) : HasDerivAt (fun s => (q s, p s, u s, K s, F s))
      (edgeField (edgePar ε δ s, s, (q s, p s, u s, K s, F s))) s := by
  have h1 := (E.dq s hs).prodMk
    ((E.dp s hs).prodMk ((E.du s hs).prodMk ((E.dK s hs).prodMk (E.dF s hs))))
  refine h1.congr_deriv ?_
  have h2 := Real.sqrt_pos.2 hs
  simp only [edgeField, edgePar, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · field_simp
  · ring

private lemma edgeField_edgePar0 (s q p u K F : ℝ) : edgeField (edgePar0, s, (q, p, u, K, F))
    = (p, s * q + 2 * q ^ 3, -q ^ 2, q * (1 - K ^ 2) / 2, (u + K * q) * F / 2) := by
  simp only [edgeField, edgePar0, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

section Limit

variable {ι : Type*} {ℓ : Filter ι} {ε δ : ι → ℝ}

private lemma eventually_edgePar (hε : Tendsto ε ℓ (𝓝 0)) (hδ : Tendsto δ ℓ (𝓝 0)) (B : ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ k in ℓ, ∀ s, |s| ≤ B → 0 < 1 + δ k * s ∧ ‖edgePar (ε k) (δ k) s - edgePar0‖ ≤
        η := by
  have h1 : Tendsto (fun k => 2 * (|δ k| * (|B| + 1))) ℓ (𝓝 0) := by
    have := (hδ.abs.mul_const (|B| + 1)).const_mul 2
    simpa using this
  have h2 : Tendsto (fun k => |ε k|) ℓ (𝓝 0) := by simpa using hε.abs
  filter_upwards [h1.eventually (gt_mem_nhds (show (0:ℝ) < min η 1 from lt_min hη one_pos)),
    h2.eventually (gt_mem_nhds hη)] with k hk hk2 s hs
  have hx : |δ k * s| ≤ |δ k| * (|B| + 1) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (hs.trans ?_) (abs_nonneg _)
    linarith [le_abs_self B]
  have hx1 : 2 * |δ k * s| < 1 := by
    have := hk.trans_le (min_le_right η 1); linarith
  have hxη : 2 * |δ k * s| < η := by
    have := hk.trans_le (min_le_left η 1); linarith
  have hδη : |δ k| ≤ η := by
    have h3 : |δ k| ≤ |δ k| * (|B| + 1) := by
      have := abs_nonneg (δ k); have := abs_nonneg B; nlinarith
    have := hk.trans_le (min_le_left η 1); have := abs_nonneg (δ k); linarith
  unfold edgePar edgePar0
  generalize δ k * s = x at *
  have h5 := abs_lt.1 (show |x| < 1 / 2 by linarith)
  have hpos : 0 < 1 + x := by linarith [h5.1]
  refine ⟨hpos, ?_⟩
  have hr : (1:ℝ) / 2 ≤ √(1 + x) := by
    refine Real.le_sqrt_of_sq_le ?_; norm_num; linarith [h5.1]
  have hr2 : √(1 + x) ^ 2 = 1 + x := Real.sq_sqrt hpos.le
  have e1 : |1 / (1 + x) - 1| ≤ η := by
    have : 1 / (1 + x) - 1 = -x / (1 + x) := by field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
    have := abs_nonneg x; nlinarith [h5.1]
  have e2 : |1 / √(1 + x) - 1| ≤ η := by
    have hr0 : 0 < √(1 + x) := by linarith
    have h6 : |1 - √(1 + x)| ≤ |x| := by
      have h7 : (1 - √(1 + x)) * (1 + √(1 + x)) = -x := by nlinarith
      have h8 : |1 - √(1 + x)| * (1 + √(1 + x)) = |x| := by
        rw [← abs_of_pos (by positivity : 0 < 1 + √(1 + x)), ← abs_mul, h7, abs_neg]
      nlinarith [abs_nonneg (1 - √(1 + x))]
    have : 1 / √(1 + x) - 1 = (1 - √(1 + x)) / √(1 + x) := by field_simp
    rw [this, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    have := abs_nonneg x; nlinarith
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_mk, Prod.norm_mk, Prod.norm_mk,
    sub_zero, sub_zero]
  simp only [Real.norm_eq_abs]
  exact max_le hk2.le (max_le hδη (max_le e1 e2))

-- First component of a vector-valued derivative.
private lemma hasDerivAt_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : ℝ → E₁ × E₂} {f' : E₁ × E₂} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun x => (f x).1) f'.1 x :=
  (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt x h

-- Second component of a vector-valued derivative.
private lemma hasDerivAt_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : ℝ → E₁ × E₂} {f' : E₁ × E₂} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun x => (f x).2) f'.2 x :=
  (ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt x h

private lemma HastingsMcLeod.tendsto_twExponent {q : ℝ → ℝ} (H : HastingsMcLeod q) :
    Tendsto (twExponent q)
    atTop (𝓝 0) := by
  have h1 : Tendsto (fun s => ∫ x in Ioi s, q x) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have h2 : Tendsto (fun s => ∫ x in Ioi s, x * q x ^ 2) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have h3 : Tendsto (fun s => s * sqTail q s) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop 0] with s hs
      exact mul_nonneg hs (integral_nonneg fun _ => sq_nonneg _)
    · filter_upwards with s
      unfold sqTail
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((H.integrableOn_sq s).const_mul s)
        (H.integrableOn_mul_sq s) measurableSet_Ioi fun x hx => ?_
      exact mul_le_mul_of_nonneg_right (le_of_lt hx) (sq_nonneg _)
  have h4 := h1.add (h2.sub h3)
  rw [sub_zero, add_zero] at h4
  exact h4.congr fun s => (H.twExponent_eq s).symm

/-- The state `(q(s), q'(s), ∫ₛ^∞ q², 1, exp(-(1/2) ∫ₛ^∞ (q(x) + (x - s) q(x)²) dx))` attached to a
function `q`. -/
private def limitState (q : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (q s, deriv q s, sqTail q s, 1, Real.exp (-(1 / 2) * twExponent q s))

private lemma HastingsMcLeod.hasDerivAt_limitState {q : ℝ → ℝ} (H : HastingsMcLeod q) (s : ℝ) :
    HasDerivAt (limitState q) (edgeField (edgePar0, s, limitState q s)) s := by
  have hF := ((H.hasDerivAt_twExponent s).const_mul (-(1 / 2) : ℝ)).exp
  have h1 := (H.dq s).prodMk ((H.dp s).prodMk ((H.hasDerivAt_sqTail s).prodMk
    ((hasDerivAt_const s (1:ℝ)).prodMk hF)))
  refine h1.congr_deriv ?_
  unfold limitState
  rw [edgeField_edgePar0]
  simp only [Prod.mk.injEq, true_and]
  refine ⟨by ring, by ring⟩

variable {q p u K F G : ι → ℝ → ℝ} {Ki : ι → ℝ}

-- Identification of the limit along an ultrafilter for large arguments.
private lemma eventually_eq_limitState {S c M : ℝ} (hc : 0 ≤ c) {Y : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ}
    (hY : ∀ s, S < s → HasDerivAt Y (edgeField (edgePar0, s, Y s)) s)
    (hq0 : ∀ s, S < s → 0 < (Y s).1) (hq : ∀ s, S < s → (Y s).1 ≤ c * Real.exp (-s))
    (hqG : Tendsto (fun s => (Y s).1 * Real.exp (-logAiry s)) atTop (𝓝 1))
    (hp0 : ∀ s, S < s → (Y s).2.1 ≤ 0) (hpM : ∀ s, S < s → |(Y s).2.1| ≤ M)
    (hu : Tendsto (fun s => (Y s).2.2.1) atTop (𝓝 0))
    (hK : Tendsto (fun s => (Y s).2.2.2.1) atTop (𝓝 1))
    (hF : Tendsto (fun s => (Y s).2.2.2.2) atTop (𝓝 1)) {Q : ℝ → ℝ} (H : HastingsMcLeod Q) :
    ∀ᶠ s in atTop, Y s = limitState Q s := by
  have hY' : ∀ s, S < s → HasDerivAt Y ((Y s).2.1, s * (Y s).1 + 2 * (Y s).1 ^ 3, -(Y s).1 ^ 2,
      (Y s).1 * (1 - (Y s).2.2.2.1 ^ 2) / 2,
      ((Y s).2.2.1 + (Y s).2.2.2.1 * (Y s).1) * (Y s).2.2.2.2 / 2) s := by
    intro s hs
    have h1 := hY s hs
    rwa [← edgeField_edgePar0]
  have d1 := fun s hs => hasDerivAt_fst (hY' s hs)
  have d2 := fun s hs => hasDerivAt_fst (hasDerivAt_snd (hY' s hs))
  have d3 := fun s hs => hasDerivAt_fst (hasDerivAt_snd (hasDerivAt_snd (hY' s hs)))
  have d4 := fun s hs => hasDerivAt_fst (hasDerivAt_snd
      (hasDerivAt_snd (hasDerivAt_snd (hY' s hs))))
  have d5 := fun s hs => hasDerivAt_snd (hasDerivAt_snd
      (hasDerivAt_snd (hasDerivAt_snd (hY' s hs))))
  simp only at d1 d2 d3 d4 d5
  -- the first two components
  obtain ⟨M', hM'⟩ := H.eventually_deriv
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 (hM'.and (H.eventually_pos.and
    (H.eventually_le.and (eventually_gt_atTop S))))
  have hratio : Tendsto (fun s => Q s / (Y s).1) atTop (𝓝 1) := by
    have h1 := H.asy.div hqG one_ne_zero
    rw [div_one] at h1
    refine h1.congr fun s => ?_
    have := Real.exp_pos (-logAiry s)
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ this.ne']
  have hle : ∀ s, S₁ < s → S < s := fun s hs => (hS₁ s hs.le).2.2.2
  have h12 := painleve_unique (S := S₁) (C := max c 2) (M := max M M')
    (fun s hs => d1 s (hle s hs)) (fun s hs => d2 s (hle s hs)) (fun s _ => H.dq s)
    (fun s _ => H.dp s) (fun s hs => hq0 s (hle s hs)) (fun s hs => (hS₁ s hs.le).2.1.le)
    (fun s hs => (hq s (hle s hs)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le))
    (fun s hs => ((hS₁ s hs.le).2.2.1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le))
    (fun s hs => hp0 s (hle s hs)) (fun s hs => (hpM s (hle s hs)).trans (le_max_left _ _))
    (fun s hs => (hS₁ s hs.le).1.2.trans (le_max_right _ _)) hratio
  -- the third component
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.1 (h12.and (eventually_gt_atTop S))
  have h3 : ∀ s, S₂ ≤ s → (Y s).2.2.1 = sqTail Q s := by
    intro s hs
    have h4 := abs_le_exp_of_abs_deriv_le (s₁ := s) (C := 0)
      (fun x hx => (d3 x (hS₂ x (hs.trans hx)).2).fun_sub (H.hasDerivAt_sqTail x))
      (fun x hx => by rw [(hS₂ x (hs.trans hx)).1.1]; simp)
      (by simpa using hu.sub (tendsto_sqTail Q))
    rw [zero_mul] at h4
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h4)
  -- the fourth component
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.1 ((eventually_ge_atTop S₂).and
    ((eventually_exp_neg_le (3 / 2 * c) (show (0:ℝ) < 1 / 2 by norm_num)).and
      (hK.eventually (Metric.ball_mem_nhds 1 one_pos))))
  have h4 : ∀ s, S₃ ≤ s → (Y s).2.2.2.1 - 1 = 0 := by
    have hKb : ∀ s, S₃ ≤ s → |(Y s).2.2.2.1 - 1| ≤ 1 := by
      intro s hs
      have := (hS₃ s hs).2.2
      rw [Real.dist_eq] at this
      exact this.le
    refine eq_zero_of_contraction (m0 := 1) zero_le_one hKb fun m hm hrm s hs => ?_
    have h5 := abs_le_exp_of_abs_deriv_le (s₁ := s) (C := 3 / 2 * c * m)
      (fun x hx => (d4 x (hS₂ x (hS₃ x (hs.trans hx)).1).2).sub_const 1) (fun x hx => ?_)
      (by simpa using hK.sub_const 1)
    · refine h5.trans ?_
      have := (hS₃ s hs).2.1
      calc 3 / 2 * c * m * Real.exp (-s) = 3 / 2 * c * Real.exp (-s) * m := by ring
        _ ≤ 1 / 2 * m := by gcongr
        _ = m / 2 := by ring
    · have hx' := hs.trans hx
      have hxS := (hS₂ x (hS₃ x hx').1).2
      have e1 := hq0 x hxS; have e2 := hq x hxS
      have e3 := hKb x hx'; have e4 := hrm x hx'
      have e5 : (Y x).1 * (1 - (Y x).2.2.2.1 ^ 2) / 2
          = (Y x).1 * -((Y x).2.2.2.1 - 1) * ((Y x).2.2.2.1 + 1) / 2 := by ring
      have e6 : |(Y x).2.2.2.1 + 1| ≤ 3 := by
        have := abs_le.1 e3; rw [abs_le]; constructor <;> linarith [this.1, this.2]
      rw [e5, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos e1, abs_of_pos (two_pos : (0:ℝ) < 2)]
      calc (Y x).1 * |(Y x).2.2.2.1 - 1| * |(Y x).2.2.2.1 + 1| / 2
          ≤ (c * Real.exp (-x)) * m * 3 / 2 := by gcongr
        _ = _ := by ring
  -- the fifth component
  have h5 : ∀ s, S₃ ≤ s → (Y s).2.2.2.2 = Real.exp (-(1 / 2) * twExponent Q s) := by
    intro s hs
    have h6 := abs_le_exp_of_abs_deriv_le (s₁ := s) (C := 0)
      (f := fun x => (Y x).2.2.2.2 * Real.exp (1 / 2 * twExponent Q x) - 1)
      (fun x hx => ((d5 x (hS₂ x (hS₃ x (hs.trans hx)).1).2).fun_mul
        (((H.hasDerivAt_twExponent x).const_mul (1 / 2 : ℝ)).exp)).sub_const 1) (fun x hx => ?_) ?_
    · rw [zero_mul] at h6
      have h7 := sub_eq_zero.1 (abs_nonpos_iff.1 h6)
      have h8 : Real.exp (1 / 2 * twExponent Q s) * Real.exp (-(1 / 2) * twExponent Q s) = 1 := by
        rw [← Real.exp_add]; simp
      calc (Y s).2.2.2.2 = (Y s).2.2.2.2 * (Real.exp (1 / 2 * twExponent Q s)
            * Real.exp (-(1 / 2) * twExponent Q s)) := by rw [h8, mul_one]
        _ = _ := by rw [← mul_assoc, h7, one_mul]
    · have hx' := hs.trans hx
      have hxS := hS₃ x hx'
      have e1 := sub_eq_zero.1 (h4 x hx')
      rw [h3 x hxS.1, e1, ← (hS₂ x hxS.1).1.1]
      have : (sqTail Q x + 1 * Q x) * (Y x).2.2.2.2 / 2 * Real.exp (1 / 2 * twExponent Q x)
          + (Y x).2.2.2.2 * (Real.exp (1 / 2 * twExponent Q x) * (1 / 2 * -(Q x + sqTail Q x)))
              = 0 := by
        ring
      rw [this]; simp
    · have h7 := (Real.continuous_exp.tendsto _).comp (H.tendsto_twExponent.const_mul (1 / 2 : ℝ))
      have h8 := (hF.mul h7).sub_const 1
      simpa using h8
  filter_upwards [eventually_ge_atTop S₃] with s hs
  have hs2 := (hS₃ s hs).1
  have e1 := (hS₂ s hs2).1
  have e4 := sub_eq_zero.1 (h4 s hs)
  unfold limitState
  rw [e1.1, e1.2, ← h3 s hs2, ← h5 s hs]
  ext <;> simp [e4]

/-- **The edge limit.** Along a filter, let `(q_k, p_k, u_k, K_k, F_k, G_k)` solve the scaled edge
system with parameters `ε_k → 0`, `δ_k → 0` and limits `Ki_k → 1`, and let `G_k(s) → logAiry s` for
every `s > 0`. Let `Q` satisfy the Hastings–McLeod conditions. Then
`F_k(s) → exp(-(1/2) ∫ₛ^∞ (Q(x) + (x - s) Q(x)²) dx)` for every real `s`. -/
private theorem tendsto_of_edgeSolution
    (E : ∀ k, EdgeSolution (ε k) (δ k) (q k) (p k) (u k) (K k) (F k) (G k) (Ki k))
    (hε : Tendsto ε ℓ (𝓝 0)) (hδ : Tendsto δ ℓ (𝓝 0))
    (hG : ∀ s, 0 < s → Tendsto (fun k => G k s) ℓ (𝓝 (logAiry s))) (hK : Tendsto Ki ℓ (𝓝 1))
    {Q : ℝ → ℝ} (H : HastingsMcLeod Q) (s₀ : ℝ) :
    Tendsto (fun k => F k s₀) ℓ (𝓝 (Real.exp (-(1 / 2) * twExponent Q s₀))) := by
  -- constants
  obtain ⟨c, hcd⟩ : ∃ c, c = 2 * Real.exp (logAiry 2 + 3) := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hcd]; positivity
  have hcK : 0 ≤ coeffConst c := by unfold coeffConst; positivity
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨S, hS2, hS3, hS4⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (((tendsto_exp_neg (4 * c ^ 2)).eventually (gt_mem_nhds hlog2)).and
      ((tendsto_exp_neg (coeffConst c)).eventually (gt_mem_nhds one_pos)))).exists
  have hgood : ∀ᶠ k in ℓ, 4 * δ k ≤ 1 ∧ ε k ≤ 1 ∧ 2 * Real.exp (G k 2 + 2) ≤ c ∧ |Ki k| ≤ 2 := by
    have h1 : ∀ᶠ k in ℓ, δ k < 1 / 4 := hδ.eventually (gt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ k in ℓ, ε k < 1 := hε.eventually (gt_mem_nhds one_pos)
    have h3 : ∀ᶠ k in ℓ, G k 2 < logAiry 2 + 1 :=
      (hG 2 two_pos).eventually (gt_mem_nhds (by linarith))
    have h4 : ∀ᶠ k in ℓ, |Ki k| < 2 := hK.abs.eventually (gt_mem_nhds (by simp))
    filter_upwards [h1, h2, h3, h4] with k k1 k2 k3 k4
    refine ⟨by linarith, k2.le, ?_, k4.le⟩
    rw [hcd]
    have : Real.exp (G k 2 + 2) ≤ Real.exp (logAiry 2 + 3) := Real.exp_le_exp.2 (by linarith)
    linarith
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hεU := hε.mono_left hU
  have hδU := hδ.mono_left hU
  have hgU := hgood.filter_mono hU
  have hexp1 : ∀ s : ℝ, S < s → Real.exp (-s) ≤ 1 := fun s hs =>
    Real.exp_le_one_iff.2 (by linarith)
  -- the limit along the ultrafilter
  obtain ⟨Y, hYlim, hYd⟩ :=
      exists_limit_of_ode locallyLipschitz_edgeField U (θ₀ := edgePar0) (a := S)
    (M := c + (2 + 3 * c ^ 2) * c + c ^ 2 + 3 + 1)
    (y := fun k s => (q k s, p k s, u k s, K k s, F k s)) (θ := fun k s => edgePar (ε k) (δ k) s)
    (Eventually.of_forall fun k s hs => (E k).vec ((E k).dom (by linarith)))
    (by
      filter_upwards [hgU] with k ⟨g1, g2, g3, g4⟩ s hs
      have hd := (E k).dom (show 0 ≤ s by linarith)
      obtain ⟨b1, b2, -⟩ := (E k).bounds g1 g2 hS2 g3 hS3 hs.le
      have b3 := (E k).abs_p_le g1 g2 hS2 g3 hS3 hs.le
      have b4 := (E k).abs_K_sub_le g1 g2 hS2 g3 hS3 hS4 g4 hs.le
      have b5 := (E k).q_pos s hd
      have b6 := (E k).u_nonneg s hd
      have b7 := (E k).F_nonneg s hd
      have b8 := (E k).F_le s hd
      have e1 := hexp1 s hs
      have c1 : c * Real.exp (-s) ≤ c := mul_le_of_le_one_right hc e1
      have c2 : c ^ 2 * Real.exp (-s) ≤ c ^ 2 := mul_le_of_le_one_right (sq_nonneg c) e1
      have c3 : coeffConst c * Real.exp (-s) ≤ 1 := by
        have : Real.exp (-s) ≤ Real.exp (-S) := Real.exp_le_exp.2 (by linarith)
        have : coeffConst c * Real.exp (-s) ≤ coeffConst c * Real.exp (-S) := by gcongr
        linarith
      have c4 : |K k s| ≤ 3 := by
        have : K k s = (K k s - Ki k) + Ki k := by ring
        rw [this]; exact (abs_add_le _ _).trans (by linarith)
      have c5 : 0 ≤ (2 + 3 * c ^ 2) * c := by positivity
      have c6 : 0 ≤ c ^ 2 := sq_nonneg c
      simp only [Prod.norm_mk, Real.norm_eq_abs]
      rw [abs_of_pos b5, abs_of_nonneg b6, abs_of_nonneg b7]
      refine max_le (by linarith)
        (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))))
    (fun s₁ η hη => by
      filter_upwards [eventually_edgePar hεU hδU |s₁| hη] with k hk s hs
      refine (hk s ?_).2
      rw [abs_of_pos (by linarith [hs.1])]
      exact hs.2.trans (le_abs_self _))
  have l1 := fun s hs => (hYlim s hs).fst_nhds
  have l2 := fun s hs => (hYlim s hs).snd_nhds.fst_nhds
  have l3 := fun s hs => (hYlim s hs).snd_nhds.snd_nhds.fst_nhds
  have l4 := fun s hs => (hYlim s hs).snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have l5 := fun s hs => (hYlim s hs).snd_nhds.snd_nhds.snd_nhds.snd_nhds
  simp only at l1 l2 l3 l4 l5
  have hGU : ∀ s, 0 < s → Tendsto (fun k => G k s) U (𝓝 (logAiry s)) := fun s hs =>
    (hG s hs).mono_left hU
  -- bounds of the limit
  have m1 : ∀ s, S < s → Real.exp (logAiry s - 1 / s) ≤ (Y s).1 := by
    intro s hs
    have h1 := (Real.continuous_exp.tendsto _).comp ((hGU s (by linarith)).sub_const (1 / s))
    refine le_of_tendsto_of_tendsto h1 (l1 s hs) ?_
    filter_upwards [hgU] with k ⟨g1, _, _, _⟩
    have hd := (E k).dom (show 0 ≤ s by linarith)
    have h2 := (E k).log_ge g1 (show 2 ≤ s by linarith)
    exact (Real.le_log_iff_exp_le ((E k).q_pos s hd)).1 (by linarith)
  have m2 : ∀ s, S < s → (Y s).1 ≤ Real.exp (logAiry s + 4 * c ^ 2 * Real.exp (-s)) := by
    intro s hs
    have h1 := (Real.continuous_exp.tendsto _).comp
      ((hGU s (by linarith)).add_const (4 * c ^ 2 * Real.exp (-s)))
    refine le_of_tendsto_of_tendsto (l1 s hs) h1 ?_
    filter_upwards [hgU] with k ⟨g1, g2, g3, _⟩
    have hd := (E k).dom (show 0 ≤ s by linarith)
    have h2 := ((E k).bounds g1 g2 hS2 g3 hS3 hs.le).2.2
    exact (Real.log_le_iff_le_exp ((E k).q_pos s hd)).1 (by linarith)
  have m3 : ∀ s, S < s → (Y s).1 ≤ c * Real.exp (-s) := by
    intro s hs
    refine le_of_tendsto (l1 s hs) ?_
    filter_upwards [hgU] with k ⟨g1, g2, g3, _⟩
    exact ((E k).bounds g1 g2 hS2 g3 hS3 hs.le).1
  have m4 : ∀ s, S < s → (Y s).2.1 ≤ 0 := fun s hs =>
    le_of_tendsto (l2 s hs) (Eventually.of_forall fun k => (E k).p_nonpos (by linarith))
  have m5 : ∀ s, S < s → |(Y s).2.1| ≤ (2 + 3 * c ^ 2) * c := by
    intro s hs
    refine le_of_tendsto (l2 s hs).abs ?_
    filter_upwards [hgU] with k ⟨g1, g2, g3, _⟩
    exact (E k).abs_p_le g1 g2 hS2 g3 hS3 hs.le
  have m6 : Tendsto (fun s => (Y s).2.2.1) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_exp_neg (c ^ 2))
    · filter_upwards [eventually_gt_atTop S] with s hs
      exact ge_of_tendsto (l3 s hs) (Eventually.of_forall fun k =>
        (E k).u_nonneg s ((E k).dom (by linarith)))
    · filter_upwards [eventually_gt_atTop S] with s hs
      refine le_of_tendsto (l3 s hs) ?_
      filter_upwards [hgU] with k ⟨g1, g2, g3, _⟩
      exact ((E k).bounds g1 g2 hS2 g3 hS3 hs.le).2.1
  have m7 : Tendsto (fun s => (Y s).2.2.2.1) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s => (Y s).2.2.2.1 - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_exp_neg (coeffConst c))
      filter_upwards [eventually_gt_atTop S] with s hs
      refine le_of_tendsto ((l4 s hs).sub (hK.mono_left hU)).norm ?_
      filter_upwards [hgU] with k ⟨g1, g2, g3, g4⟩
      exact (E k).abs_K_sub_le g1 g2 hS2 g3 hS3 hS4 g4 hs.le
    simpa using h1.add_const 1
  have m8 : Tendsto (fun s => (Y s).2.2.2.2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s => 1 - (c ^ 2 + 3 * c) * Real.exp (-s)) atTop (𝓝 1) := by
      simpa using (tendsto_exp_neg (c ^ 2 + 3 * c)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop S] with s hs
      refine ge_of_tendsto (l5 s hs) ?_
      filter_upwards [hgU] with k ⟨g1, g2, g3, g4⟩
      exact (E k).F_ge g1 g2 hS2 g3 hS3 hS4 g4 hs.le
    · filter_upwards [eventually_gt_atTop S] with s hs
      exact le_of_tendsto (l5 s hs) (Eventually.of_forall fun k =>
        (E k).F_le s ((E k).dom (by linarith)))
  have m9 : Tendsto (fun s => (Y s).1 * Real.exp (-logAiry s)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-(1 / s))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun s : ℝ => -(1 / s)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
      have h3 := (Real.continuous_exp.tendsto _).comp h2
      rwa [Real.exp_zero] at h3
    have h4 : Tendsto (fun s : ℝ => Real.exp (4 * c ^ 2 * Real.exp (-s))) atTop (𝓝 1) := by
      have h3 := (Real.continuous_exp.tendsto _).comp (tendsto_exp_neg (4 * c ^ 2))
      rwa [Real.exp_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h4 ?_ ?_
    · filter_upwards [eventually_gt_atTop S] with s hs
      have h5 := mul_le_mul_of_nonneg_right (m1 s hs) (Real.exp_pos (-logAiry s)).le
      rw [← Real.exp_add] at h5
      refine le_trans (le_of_eq ?_) h5
      congr 1; ring
    · filter_upwards [eventually_gt_atTop S] with s hs
      have h5 := mul_le_mul_of_nonneg_right (m2 s hs) (Real.exp_pos (-logAiry s)).le
      rw [← Real.exp_add] at h5
      refine h5.trans (le_of_eq ?_)
      congr 1; ring
  have hev := eventually_eq_limitState hc hYd
      (fun s hs => (Real.exp_pos _).trans_le (m1 s hs)) m3 m9 m4
    m5 m6 m7 m8 H
  obtain ⟨s₁, hs₁, hs₀, hsS⟩ :=
      (hev.and ((eventually_ge_atTop s₀).and (eventually_gt_atTop S))).exists
  -- transport to the left
  have hB : ∀ s ∈ Icc s₀ s₁, |s| ≤ max |s₀| |s₁| := fun s hs => abs_le_max_abs_abs hs.1 hs.2
  have hfin := tendsto_of_ode_backward locallyLipschitz_edgeField (ℓ := (U : Filter ι))
      (θ₀ := edgePar0) hs₀
    (Y := limitState Q) (fun s _ => H.hasDerivAt_limitState s)
    (y := fun k s => (q k s, p k s, u k s, K k s, F k s)) (θ := fun k s => edgePar (ε k) (δ k) s)
    (by
      filter_upwards [eventually_edgePar hεU hδU (max |s₀| |s₁|) one_pos] with k hk s hs
      exact (E k).vec (hk s (hB s hs)).1)
    (fun η hη => by
      filter_upwards [eventually_edgePar hεU hδU (max |s₀| |s₁|) hη] with k hk s hs
      exact (hk s (hB s hs)).2)
    (by have := hYlim s₁ hsS; rwa [hs₁] at this)
  exact hfin.snd_nhds.snd_nhds.snd_nhds.snd_nhds

/-- **The edge limit for special shapes.** Let `i_k → ∞` along a filter, let the `b_k` be arbitrary,
and put `p = 2 i_k + 2` and `n = p + 2 b_k + 1`. Let `Q` satisfy the Hastings–McLeod conditions. For
every real `s`, the distribution function at `t₀ + σ s` of the largest eigenvalue of
`c₁ c₁ᵀ + ⋯ + c_p c_pᵀ`, for independent standard Gaussian vectors `cⱼ` in `ℝⁿ`, converges to
`exp(-(1/2) ∫ₛ^∞ (Q(x) + (x - s) Q(x)²) dx)`, where
`t₀ = edgeCentre b_k (2 i_k) = (√(n-1) + √(p-1))²` and `σ = edgeScale b_k (2 i_k)`. -/
theorem tendsto_largestEigCdf_edge {b i : ι → ℕ} (hi : Tendsto i ℓ atTop) {Q : ℝ → ℝ}
    (H : HastingsMcLeod Q) (s : ℝ) :
    Tendsto (fun k => largestEigCdf (2 * i k + 1 + 1 + (2 * b k + 1)) (2 * i k + 1 + 1)
      (edgeCentre (b k) (2 * i k) + edgeScale (b k) (2 * i k) * s)) ℓ
      (𝓝 (Real.exp (-(1 / 2) * twExponent Q s))) := by
  have h2i : Tendsto (fun k => 2 * i k) ℓ atTop := tendsto_atTop_mono (fun k => by omega) hi
  exact tendsto_of_edgeSolution (fun k => edgeSolution_largestEigCdf (b k) (j := 2 * i k)
      ⟨i k, rfl⟩) (tendsto_edgeEps h2i)
    (tendsto_edgeDel h2i) (fun s hs => tendsto_logComp h2i hs) (tendsto_edgeCoeffLim hi) H s

end Limit

end

end MathlibExt.Probability.TracyWidom

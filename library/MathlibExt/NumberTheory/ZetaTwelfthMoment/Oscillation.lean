/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Shell
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import MathlibExt.Analysis.Calculus.UniformNonstationaryPhase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonstationary frequencies on a logarithmic shell

At the zero frequency normalize the derivative by the height divided by `X`.
For frequencies `m` beyond the stationary range normalize by `m X`. Both
normalized derivatives belong to one compact family separated from zero.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Set Filter MeasureTheory Complex
open scoped Real FourierTransform SchwartzMap ContDiff Topology Interval

variable (A : 𝓢(ℝ, ℂ))

private def wave (X t m u : ℝ) : ℂ :=
  cexp (↑(t / X * logRatio X⁻¹ u - 2 * π * (m * X) * u) * I)

private lemma transform {X : ℝ} (hX : 0 < X) (G d t m : ℝ) :
    𝓕 (shell A hX G d t) m =
      ∫ u in (1 / 2 : ℝ)..5, weight A X⁻¹ (G / X) d u * wave X t m u := by
  let f (u : ℝ) := weight A X⁻¹ (G / X) d u * wave X t m u
  have hs (x : ℝ) (hx : x ∉ Ioc (1 / 2 : ℝ) 5) : f x = 0 := by
    have he : x ≤ 1 ∨ 4 ≤ x := by
      by_contra! h
      exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [f, weight_zero A _ _ _ he]
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    intervalIntegral.integral_of_le (by norm_num),
    setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  have hc := Measure.integral_comp_mul_left f X⁻¹
  rw [inv_inv, abs_of_pos hX] at hc
  rw [← inv_smul_smul₀ hX.ne' (∫ u, f u), ← hc, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change _ • piece A X G d t x = X⁻¹ • f (X⁻¹ * x)
  rw [show X⁻¹ * x = x / X by ring]
  have he : t / X * logRatio X⁻¹ (x / X) - 2 * π * (m * X) * (x / X) =
      -2 * π * x * m + t / X * logRatio X⁻¹ (x / X) := by field_simp; ring
  simp only [f, piece, wave, he, ofReal_add, add_mul, Complex.exp_add, smul_eq_mul, real_smul]
  ring

private def scales : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc 0 2 ×ˢ Icc 0 2 ×ˢ ({(1, 0)} ∪ Icc (-1) 1 ×ˢ {2 * π})

private lemma uniform (k : ℕ) :
    ∃ C : ℝ, ∀ (X : ℝ) (hX : 0 < X) (G d t m r a b : ℝ),
      (X⁻¹, G / X, d, a, b) ∈ scales → r * a = t / X → r * b = 2 * π * (m * X) →
      |r| ^ k * ‖𝓕 (shell A hX G d t) m‖ ≤ C := by
  let B := fun q : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦ weight A q.1.1 q.1.2.1 q.1.2.2.1 q.2
  let D := fun q : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦
    q.1.2.2.2.1 / (q.2 * (q.2 + q.1.1)) + q.1.2.2.2.2
  have hK : IsCompact scales := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_singleton.union (isCompact_Icc.prod isCompact_singleton))))
  have hk (q) (hq : q ∈ scales ×ˢ [[1 / 2, (5 : ℝ)]]) :
      0 ≤ q.1.1 ∧ 1 / 2 ≤ q.2 := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 5)] at hq
    exact ⟨hq.1.1.1, hq.2.1⟩
  have hB (q) (hq : q ∈ scales ×ˢ [[1 / 2, (5 : ℝ)]]) : ContDiffAt ℝ ∞ B q := by
    obtain ⟨hp, hu⟩ := hk q hq
    unfold B
    exact weight_smooth A (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hp
      (by linarith)
  have hD (q) (hq : q ∈ scales ×ˢ [[1 / 2, (5 : ℝ)]]) : ContDiffAt ℝ ∞ D q := by
    obtain ⟨hp, hu⟩ := hk q hq
    have hn : 0 < q.2 := by linarith
    unfold D
    fun_prop (disch := positivity)
  have hne (q) (hq : q ∈ scales ×ˢ [[1 / 2, (5 : ℝ)]]) : D q ≠ 0 := by
    obtain ⟨hp, hu⟩ := hk q hq
    have h : 1 / 4 ≤ q.2 * (q.2 + q.1.1) := by nlinarith
    have hn : 0 < q.2 * (q.2 + q.1.1) := by linarith
    unfold D
    rcases hq.1.2.2.2 with h0 | ⟨ha, hb⟩
    · rw [mem_singleton_iff] at h0
      rw [h0]
      simpa using (one_div_pos.mpr hn).ne'
    · rw [mem_singleton_iff] at hb
      rw [hb]
      have hlow : -4 ≤ q.1.2.2.2.1 / (q.2 * (q.2 + q.1.1)) :=
        (le_div_iff₀ hn).mpr (by linarith [ha.1])
      linarith [Real.pi_gt_three]
  have hz (p) (_hp : p ∈ scales) (x) (hx : x ∈ ({1 / 2, 5} : Set ℝ)) : B =ᶠ[𝓝 (p, x)] 0 := by
    have h : x < 1 ∨ 4 < x := by
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
    rcases h with h | h
    · filter_upwards [continuousAt_snd (gt_mem_nhds h)] with q hq
      exact weight_zero A _ _ _ (Or.inl (le_of_lt hq))
    · filter_upwards [continuousAt_snd (lt_mem_nhds h)] with q hq
      exact weight_zero A _ _ _ (Or.inr (le_of_lt hq))
  obtain ⟨C, hC⟩ := intervalIntegral.uniform_nonstationary_phase hK hB hD hne hz k
  refine ⟨C, fun X hX G d t m r a b hp ha hb ↦ ?_⟩
  have hs := hC _ hp (-(r : ℂ) * I) (wave X t m) (fun x _ ↦ norm_exp_ofReal_mul_I _)
  simp only [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hs
  rw [transform]
  apply hs
  intro u hu
  rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 5)] at hu
  have h1 := (hasDerivAt_logRatio (inv_pos.mpr hX) (by linarith [hu.1] : 0 < u)).const_mul (t / X)
  have h2 := (hasDerivAt_id' u).const_mul (2 * π * (m * X))
  unfold wave D
  convert (((h1.sub h2).ofReal_comp).mul_const I).cexp using 1
  simp only [Pi.sub_apply, ← ha, ← hb, ofReal_sub, ofReal_mul, ofReal_add, ofReal_div,
    ofReal_neg, ofReal_one]
  ring

/-- **Decay away from the stationary frequencies.** For each Schwartz function `A` there
exists `C > 0` such that for `X ≥ 1`, `0 ≤ G/X ≤ 2`, `0 ≤ d ≤ 2` and any real height `t`,
the norm of the Fourier transform of the shell at zero times `|t/X|` is at most `C`.
At each real `m ≠ 0` with `|t/X| ≤ |m X|`, its norm at `m` times `(m X)²` is at most `C`. -/
public theorem shell_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (hX : 0 < X) (G d t : ℝ),
      1 ≤ X → G / X ∈ Icc (0 : ℝ) 2 → d ∈ Icc (0 : ℝ) 2 →
      |t / X| * ‖𝓕 (shell A hX G d t) 0‖ ≤ C ∧
      ∀ m : ℝ, m ≠ 0 → |t / X| ≤ |m * X| →
        (m * X) ^ 2 * ‖𝓕 (shell A hX G d t) m‖ ≤ C := by
  obtain ⟨C₁, h₁⟩ := uniform A 1
  obtain ⟨C₂, h₂⟩ := uniform A 2
  refine ⟨max 1 (max C₁ C₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro X hX G d t h1 hg hd
  have hx : X⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr hX).le, inv_le_one_of_one_le₀ h1⟩
  constructor
  · have he := h₁ X hX G d t 0 (t / X) 1 0 ⟨hx, hg, hd, Or.inl rfl⟩ (by ring) (by ring)
    rw [pow_one] at he
    exact he.trans ((le_max_left _ _).trans (le_max_right _ _))
  intro m hm hmt
  have hn := mul_ne_zero hm hX.ne'
  have ha : t / X / (m * X) ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, div_le_iff₀ (abs_pos.mpr hn), one_mul]
    exact hmt
  have he := h₂ X hX G d t m (m * X) (t / X / (m * X)) (2 * π)
    ⟨hx, hg, hd, Or.inr ⟨ha, rfl⟩⟩ (by field_simp) (by ring)
  rw [sq_abs] at he
  exact he.trans ((le_max_right _ _).trans (le_max_right _ _))

end MetaMathlibExt.ZetaTwelfthMoment

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.IdentDistrib
import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A Brownian envelope for the log-odds

* For a Brownian motion `B` with continuous paths and `t > 0`,
  `supAbs B t = |sup_{[0,t]} B| + |sup_{[0,t]} (-B)|` bounds `|B|` on `[0, t]`. By the reflection
  principle both suprema have the law of `|B_t|`, so `supAbs B t` has exponential moments of
  every order (`integrable_exp_supAbs`) and `E (supAbs B t)^(2j) ≤ C_j t^j`
  (`integral_supAbs_pow_le`).
* `path_envelope`: under the parameter conditions `Params`, a continuous path with
  `y_t = y₀ + ∫_0^t g(y) + κ w_t` and `|κ w| ≤ R` on `[0, T]` satisfies
  `|y_t| ≤ |y₀| + c T + 2 R` there, with `c = driftBd`, because the drift `g = logDrift` is bounded
  above, and bounded below on `y ≤ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {K β b γ σ I₀ : ℝ}

/-! ### The supremum of a Brownian path -/

/-- `|sup_{[0,t]} B| + |sup_{[0,t]} (-B)|`, which bounds `|B|` on `[0, t]` if the path is continuous
(`abs_le_supAbs`). -/
noncomputable def supAbs (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  |⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω| + |⨆ s : Set.Icc (0 : ℝ≥0) t, (-B) s ω|

theorem supAbs_nonneg (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : 0 ≤ supAbs B t ω :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem le_iSup_path {g : ℝ≥0 → ℝ} (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t) :
    g s ≤ ⨆ s : Set.Icc (0 : ℝ≥0) t, g s := by
  have hb : BddAbove (Set.range fun s : Set.Icc (0 : ℝ≥0) t ↦ g s) := by
    have h := isCompact_Icc.bddAbove_image (hg.continuousOn (s := Set.Icc (0 : ℝ≥0) t))
    rwa [Set.image_eq_range] at h
  exact le_ciSup hb ⟨s, bot_le, hst⟩

theorem abs_le_supAbs {ω : Ω} (hc : Continuous fun t ↦ B t ω) {s t : ℝ≥0} (hst : s ≤ t) :
    |B s ω| ≤ supAbs B t ω := by
  have h1 := le_iSup_path hc hst
  have h2 : -B s ω ≤ ⨆ s : Set.Icc (0 : ℝ≥0) t, -B s ω := le_iSup_path hc.neg hst
  refine abs_le.2 ⟨?_, ?_⟩
  · have h3 := le_abs_self (⨆ s : Set.Icc (0 : ℝ≥0) t, -B s ω)
    have h4 := abs_nonneg (⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω)
    simp only [supAbs, Pi.neg_apply]
    linarith
  · have h3 := le_abs_self (⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω)
    have h4 := abs_nonneg (⨆ s : Set.Icc (0 : ℝ≥0) t, (-B) s ω)
    simp only [supAbs]
    linarith

private theorem measurable_iSup_path (hBm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (t : ℝ≥0) :
    Measurable fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω := by
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) t)
  have : Countable S := hS
  have he : (fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω) =
      fun ω ↦ ⨆ q : S, B (q : Set.Icc (0 : ℝ≥0) t) ω := by
    funext ω
    exact (hSd.ciSup' (f := fun s : Set.Icc (0 : ℝ≥0) t ↦ B s ω)
      ((hc ω).comp continuous_subtype_val)).symm
  rw [he]
  exact Measurable.iSup fun q ↦ hBm _

/-- By the reflection principle, `sup_{[0,t]} B` has the law of `|B_t|`. -/
private theorem identDistrib_iSup (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t ↦ B t ω) {t : ℝ≥0} (ht : 0 < t) :
    IdentDistrib (fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω) (fun ω ↦ |B t ω|) P P :=
  ⟨(measurable_iSup_path hBm hc t).aemeasurable,
    (continuous_abs.measurable.comp (hBm t)).aemeasurable,
    MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.map_iSup_eq_map_abs
      hB hBm hc ht⟩

/-- By the reflection principle for `-B`, `sup_{[0,t]} (-B)` has the law of `|B_t|`. -/
private theorem identDistrib_iSup_neg (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t ↦ B t ω) {t : ℝ≥0} (ht : 0 < t) :
    IdentDistrib (fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) t, (-B) s ω) (fun ω ↦ |B t ω|) P P := by
  have h := identDistrib_iSup hB.neg (fun t ↦ (hBm t).neg) (fun ω ↦ (hc ω).neg) ht
  simpa only [Pi.neg_apply, abs_neg] using h

theorem measurable_supAbs (hBm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (t : ℝ≥0) : Measurable (supAbs B t) :=
  (continuous_abs.measurable.comp (measurable_iSup_path hBm hc t)).add
    (continuous_abs.measurable.comp (measurable_iSup_path (B := -B) (fun t ↦ (hBm t).neg)
      (fun ω ↦ (hc ω).neg) t))

/-- For a Brownian motion `B`, `E e^{l |B_t|}` is finite. -/
private theorem integrable_exp_abs (hB : IsBrownianReal B P) (l : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (l * |B t ω|)) P := by
  have hl := hB.hasLaw_eval t
  have h1 (r : ℝ) : Integrable (fun ω ↦ Real.exp (r * B t ω)) P := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := t) r
    rw [← hl.map_eq] at h
    exact h.comp_aemeasurable hl.aemeasurable
  refine ((h1 l).add (h1 (-l))).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
  · exact (Real.measurable_exp.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable hl.aemeasurable).const_mul
        l)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    rcases abs_cases (B t ω) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [Real.exp_pos (-l * B t ω)]
    · have := Real.exp_pos (l * B t ω)
      rw [mul_neg, ← neg_mul]
      linarith

/-- For a Brownian motion `B` with measurable values and continuous paths, `E e^{l supAbs B t}` is
finite for every real `l` and `t > 0`. -/
theorem integrable_exp_supAbs (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (l : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun ω ↦ Real.exp (l * supAbs B t ω)) P := by
  have hφ : Measurable fun x : ℝ ↦ Real.exp (2 * l * |x|) := by fun_prop
  have h0 : Integrable (fun ω ↦ Real.exp (2 * l * |(|B t ω|)|)) P := by
    simpa only [abs_abs] using integrable_exp_abs hB (2 * l) t
  have h1 := ((identDistrib_iSup hB hBm hc ht).comp hφ).integrable_iff.2 h0
  have h2 := ((identDistrib_iSup_neg hB hBm hc ht).comp hφ).integrable_iff.2 h0
  refine (h1.add h2).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
  · exact (Real.measurable_exp.comp
      ((measurable_supAbs hBm hc t).const_mul l)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [supAbs, Pi.add_apply, Function.comp_apply]
    set u := |⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω|
    set v := |⨆ s : Set.Icc (0 : ℝ≥0) t, (-B) s ω|
    have e1 : Real.exp (l * (u + v)) = Real.exp (l * u) * Real.exp (l * v) := by
      rw [mul_add, Real.exp_add]
    have e2 : Real.exp (2 * l * u) = Real.exp (l * u) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have e3 : Real.exp (2 * l * v) = Real.exp (l * v) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [e1, e2, e3]
    nlinarith [sq_nonneg (Real.exp (l * u) - Real.exp (l * v)), Real.exp_pos (l * u),
      Real.exp_pos (l * v)]

/-- The even moments of the standard Gaussian law. -/
noncomputable def gaussMoment (j : ℕ) : ℝ := ∫ x : ℝ, x ^ (2 * j) ∂gaussianReal 0 1

theorem gaussMoment_nonneg (j : ℕ) : 0 ≤ gaussMoment j :=
  integral_nonneg fun x ↦ (even_two_mul j).pow_nonneg x

/-- For a pre-Brownian motion `B`, `B_t^(2j)` is integrable, with expectation `t^j m_j` for
`m_j = gaussMoment j`. -/
private theorem integrable_pow_and_integral (hB : IsPreBrownianReal B P) (t : ℝ≥0) (j : ℕ) :
    Integrable (fun ω ↦ B t ω ^ (2 * j)) P ∧
      ∫ ω, B t ω ^ (2 * j) ∂P = (t : ℝ) ^ j * gaussMoment j := by
  have hl := hB.hasLaw_eval t
  have hmap : gaussianReal 0 t = (gaussianReal 0 1).map (Real.sqrt t * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt t.coe_nonneg]
  have hint0 : Integrable (fun x : ℝ ↦ x ^ (2 * j)) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (2 * j : ℕ)).integrable_norm_pow'
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [id, Real.norm_eq_abs]
    exact (even_two_mul j).pow_abs x
  have hφ : Measurable (fun x : ℝ ↦ Real.sqrt t * x) := measurable_const_mul _
  have hpow : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (2 * j)) (gaussianReal 0 t) := by fun_prop
  have hexp (x : ℝ) : (Real.sqrt t * x) ^ (2 * j) = (t : ℝ) ^ j * x ^ (2 * j) := by
    rw [mul_pow, pow_mul (Real.sqrt t), Real.sq_sqrt t.coe_nonneg]
  have hint : Integrable (fun x : ℝ ↦ x ^ (2 * j)) (gaussianReal 0 t) := by
    rw [hmap, integrable_map_measure (by fun_prop) hφ.aemeasurable]
    simp only [Function.comp_def, hexp]
    exact hint0.const_mul _
  refine ⟨?_, ?_⟩
  · rw [← hl.map_eq] at hint
    exact hint.comp_aemeasurable hl.aemeasurable
  · have h := hl.integral_comp hpow
    simp only [Function.comp_def] at h
    rw [h, hmap, integral_map hφ.aemeasurable (by fun_prop)]
    simp only [hexp]
    rw [integral_const_mul, gaussMoment]

/-- For a Brownian motion `B` with measurable values and continuous paths and `t > 0`,
`(supAbs B t)^(2j)` is integrable with `E (supAbs B t)^(2j) ≤ 2^(2j+1) m_j t^j`, where
`m_j = gaussMoment j`. -/
theorem integral_supAbs_pow_le (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun ω ↦ supAbs B t ω ^ (2 * j)) P ∧
      ∫ ω, supAbs B t ω ^ (2 * j) ∂P ≤ 2 ^ (2 * j + 1) * gaussMoment j * (t : ℝ) ^ j := by
  have hφ : Measurable fun x : ℝ ↦ |x| ^ (2 * j) := by fun_prop
  obtain ⟨hi, he⟩ := integrable_pow_and_integral hB.toIsPreBrownianReal t j
  have habs (ω : Ω) : |(|B t ω|)| ^ (2 * j) = B t ω ^ (2 * j) := by
    rw [abs_abs, (even_two_mul j).pow_abs]
  have hi' : Integrable (fun ω ↦ |(|B t ω|)| ^ (2 * j)) P := by simpa only [habs] using hi
  have hd1 := (identDistrib_iSup hB hBm hc ht).comp hφ
  have hd2 := (identDistrib_iSup_neg hB hBm hc ht).comp hφ
  have h1 : Integrable (fun ω ↦ |⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω| ^ (2 * j)) P :=
    hd1.integrable_iff.2 hi'
  have h2 : Integrable (fun ω ↦ |⨆ s : Set.Icc (0 : ℝ≥0) t, (-B) s ω| ^ (2 * j)) P :=
    hd2.integrable_iff.2 hi'
  have e1 : ∫ ω, |⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω| ^ (2 * j) ∂P = (t : ℝ) ^ j * gaussMoment j := by
    rw [← he, ← integral_congr_ae (Eventually.of_forall habs)]
    exact hd1.integral_eq
  have e2 : ∫ ω, |⨆ s : Set.Icc (0 : ℝ≥0) t, (-B) s ω| ^ (2 * j) ∂P =
      (t : ℝ) ^ j * gaussMoment j := by
    rw [← he, ← integral_congr_ae (Eventually.of_forall habs)]
    exact hd2.integral_eq
  have hle (ω : Ω) : supAbs B t ω ^ (2 * j) ≤ 2 ^ (2 * j - 1) *
      (|⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω| ^ (2 * j) +
        |⨆ s : Set.Icc (0 : ℝ≥0) t, (-B) s ω| ^ (2 * j)) :=
    add_pow_le (abs_nonneg _) (abs_nonneg _) _
  have hint : Integrable (fun ω ↦ supAbs B t ω ^ (2 * j)) P := by
    refine ((h1.add h2).const_mul (2 ^ (2 * j - 1))).mono'
      ((measurable_supAbs hBm hc t).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (supAbs_nonneg _ _ _) _)]
    exact hle ω
  refine ⟨hint, (integral_mono hint ((h1.add h2).const_mul (2 ^ (2 * j - 1))) hle).trans ?_⟩
  have h3 : ∫ ω, (2 : ℝ) ^ (2 * j - 1) * ((fun ω ↦ |⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω| ^ (2 * j)) +
      fun ω ↦ |⨆ s : Set.Icc (0 : ℝ≥0) t, (-B) s ω| ^ (2 * j)) ω ∂P =
      2 ^ (2 * j - 1) * ((t : ℝ) ^ j * gaussMoment j + (t : ℝ) ^ j * gaussMoment j) := by
    rw [integral_const_mul]
    congr 1
    refine (integral_add h1 h2).trans ?_
    rw [e1, e2]
  rw [h3]
  have hm := mul_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ j) (gaussMoment_nonneg j)
  have h4 : (2 : ℝ) ^ (2 * j - 1) ≤ 2 ^ (2 * j) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h5 := mul_le_mul_of_nonneg_right h4 hm
  rw [pow_succ]
  linarith

/-! ### The drift of the log-odds -/

/-- The constant `c = |η| + (b + γ) + σ²K² + 1`. Under `Params`, the drift of the log-odds is at
most `c` everywhere and at least `-c` on `y ≤ 0`. -/
noncomputable def driftBd (K β b γ σ : ℝ) : ℝ :=
  |sisEta β b γ| + (b + γ) + σ ^ 2 * K ^ 2 + 1

theorem driftBd_pos (hp : Params K β b γ σ I₀) : 0 < driftBd K β b γ σ := by
  have h1 := hp.γ_pos
  have h2 := hp.b_nonneg
  unfold driftBd
  positivity

theorem logDrift_eq (y : ℝ) : logDrift K β b γ σ y = sisEta β b γ - (b + γ) * Real.exp y +
    σ ^ 2 * K ^ 2 * Real.sigmoid y - σ ^ 2 * K ^ 2 / 2 := by
  rw [logDrift, sisPhi, Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

theorem logDrift_lt (hp : Params K β b γ σ I₀) (y : ℝ) :
    logDrift K β b γ σ y < driftBd K β b γ σ := by
  have h1 := hp.γ_pos
  have h2 := hp.b_nonneg
  have h3 := le_abs_self (sisEta β b γ)
  have h4 := mul_nonneg (by linarith : 0 ≤ b + γ) (Real.exp_pos y).le
  have h5 := mul_le_mul_of_nonneg_left (Real.sigmoid_le_one y) (by positivity : 0 ≤ σ ^ 2 * K ^ 2)
  have h6 : 0 ≤ σ ^ 2 * K ^ 2 := by positivity
  rw [logDrift_eq, driftBd]
  linarith

private theorem neg_driftBd_lt (hp : Params K β b γ σ I₀) {y : ℝ} (hy : y ≤ 0) :
    -driftBd K β b γ σ < logDrift K β b γ σ y := by
  have h1 := hp.γ_pos
  have h2 := hp.b_nonneg
  have h3 := neg_abs_le (sisEta β b γ)
  have h4 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 hy) (by linarith : 0 ≤ b + γ)
  have h5 := mul_nonneg (by positivity : 0 ≤ σ ^ 2 * K ^ 2) (Real.sigmoid_nonneg y)
  have h6 : 0 ≤ σ ^ 2 * K ^ 2 := by positivity
  rw [logDrift_eq, driftBd]
  linarith

theorem continuous_logDrift (K β b γ σ : ℝ) : Continuous (logDrift K β b γ σ) := by
  have he : logDrift K β b γ σ = fun y ↦ sisEta β b γ - (b + γ) * Real.exp y +
      σ ^ 2 * K ^ 2 * Real.sigmoid y - σ ^ 2 * K ^ 2 / 2 :=
    funext logDrift_eq
  rw [he]
  fun_prop

/-- **The pathwise envelope.** Under `Params`, a continuous path with
`y_t = y₀ + ∫_0^t g(y) + κ w_t`, where `g = logDrift` and `|κ w| ≤ R` on `[0, T]`, satisfies
`|y_t| ≤ |y₀| + c T + 2 R` there, with `c = driftBd`. -/
theorem path_envelope (hp : Params K β b γ σ I₀) {y w : ℝ≥0 → ℝ} (hy : Continuous y) {y₀ : ℝ}
    {T : ℝ≥0} {κ R : ℝ}
    (heq : ∀ t, y t = y₀ + (∫ u in (0 : ℝ)..t, logDrift K β b γ σ (y u.toNNReal)) + κ * w t)
    (hw : ∀ t ≤ T, |κ * w t| ≤ R) {t : ℝ≥0} (ht : t ≤ T) :
    |y t| ≤ |y₀| + driftBd K β b γ σ * T + 2 * R := by
  have hc := driftBd_pos hp
  set c := driftBd K β b γ σ
  have hR : 0 ≤ R := (abs_nonneg _).trans (hw t ht)
  have hgc : Continuous fun u : ℝ ↦ logDrift K β b γ σ (y u.toNNReal) :=
    (continuous_logDrift K β b γ σ).comp (hy.comp continuous_real_toNNReal)
  set G : ℝ → ℝ := fun s ↦ y₀ + ∫ u in (0 : ℝ)..s, logDrift K β b γ σ (y u.toNNReal) with hG
  have hGd (s : ℝ) : HasDerivAt G (logDrift K β b γ σ (y s.toNNReal)) s :=
    (hgc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add y₀
  have hline (a s : ℝ) : HasDerivAt (fun s ↦ a + c * s) c s := by
    simpa using ((hasDerivAt_id s).const_mul c).const_add a
  have hG0 : G 0 = y₀ := by simp [hG]
  have htmem : (t : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
  -- the upper bound for `G`
  have hup : G t ≤ |y₀| + c * t :=
    image_le_of_deriv_right_lt_deriv_boundary (f := G) (a := 0) (b := T)
      (fun s _ ↦ (hGd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hGd s).hasDerivWithinAt)
      (B := fun s ↦ |y₀| + c * s) (B' := fun _ ↦ c) (by rw [hG0]; simpa using le_abs_self y₀)
      (fun s ↦ hline _ s) (fun s _ _ ↦ logDrift_lt hp _) htmem
  -- the lower bound for `G`
  have hlow : -G t ≤ |y₀| + R + c * t := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f := fun s ↦ -G s) (a := 0) (b := T)
      (f' := fun s ↦ -logDrift K β b γ σ (y s.toNNReal))
      (fun s _ ↦ (hGd s).neg.continuousAt.continuousWithinAt)
      (fun s _ ↦ (hGd s).neg.hasDerivWithinAt)
      (B := fun s ↦ |y₀| + R + c * s) (B' := fun _ ↦ c) ?_ (fun s ↦ hline _ s) ?_ htmem
    · rw [hG0]
      have := neg_abs_le y₀
      linarith
    · intro s hs h
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2.le
      have h1 := heq s.toNNReal
      rw [Real.coe_toNNReal s hs.1] at h1
      have h2 := (abs_le.1 (hw _ hsT)).2
      have h3 : y s.toNNReal ≤ 0 := by
        have h4 : y s.toNNReal = G s + κ * w s.toNNReal := h1
        have h5 := mul_nonneg hc.le hs.1
        have h6 := abs_nonneg y₀
        linarith
      have h7 := neg_driftBd_lt hp h3
      linarith
  have hyt : y t = G t + κ * w t := heq t
  have hwt := abs_le.1 (hw t ht)
  have hct : c * t ≤ c * T := mul_le_mul_of_nonneg_left htmem.2 hc.le
  rw [hyt]
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [hwt.1, hwt.2]

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.ConformalSewing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The real change of coordinates for the two exponential functions -/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BankLaine

open _root_.Complex Filter Topology Metric Set ConformalWelding

/-- The exponential model used on the upper half-plane. -/
def upper (z : ℂ) : ℂ := (1 - exp z + exp z ^ 2 / 2) * exp (exp z)

/-- The zero-free model used on the lower half-plane. -/
def lower (z : ℂ) : ℂ := exp (exp z)

/-- The increasing real change of coordinates identifying the two models. -/
def seam (x : ℝ) : ℝ :=
  Real.log (Real.exp x + Real.log (1 - Real.exp x + Real.exp x ^ 2 / 2))

private def P (t : ℝ) := 1 - t + t ^ 2 / 2
private def L (t : ℝ) := t + Real.log (P t)

private lemma P_pos (t : ℝ) : 0 < P t := by
  unfold P
  nlinarith [sq_nonneg (t - 1)]

private lemma L_deriv (t : ℝ) : HasDerivAt L (t ^ 2 / (2 * P t)) t := by
  have hi := hasDerivAt_id' t
  have hp : HasDerivAt P (t - 1) t := by
    refine ((hi.const_sub 1).add ((hi.pow 2).div_const 2)).congr_deriv ?_
    ring
  refine (hi.add (hp.log (P_pos t).ne')).congr_deriv ?_
  have hn := (P_pos t).ne'
  field_simp
  unfold P
  ring

private lemma L_zero : L 0 = 0 := by simp [L, P]

private lemma L_pos {t : ℝ} (ht : 0 < t) : 0 < L t := by
  have hm : StrictMonoOn L (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x _ => (L_deriv x).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    rw [(L_deriv x).deriv]
    exact div_pos (sq_pos_of_pos hx) (mul_pos (by norm_num) (P_pos x))
  simpa only [L_zero] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht

private lemma L_small {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t ^ 3 / 6 ≤ L t ∧ P t * L t ≤ t ^ 3 / 6 := by
  have pc (s : ℝ) (hs : s ∈ Icc 0 t) : P t ≤ P s ∧ P s ≤ 1 := by
    obtain ⟨hs₀, hst⟩ := hs
    unfold P
    constructor <;> nlinarith
  have hc (s : ℝ) : HasDerivAt (fun x => x ^ 3 / 6) (s ^ 2 / 2) s := by
    refine (((hasDerivAt_id' s).pow 3).div_const 6).congr_deriv ?_
    ring
  have compare (f f' : ℝ → ℝ) (hd : ∀ s, HasDerivAt f (f' s) s)
      (hn : ∀ s ∈ Icc 0 t, 0 ≤ f' s) : f 0 ≤ f t := by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hn s (interior_subset hs))
    exact hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  constructor
  · have hv := compare _ _ (fun s => (L_deriv s).sub (hc s)) (by
      intro s hs
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := P_pos s; positivity)
        (by linarith [(pc s hs).2]))
    simpa [Pi.sub_apply, L_zero] using hv
  · have hv := compare _ _ (fun s => (hc s).sub ((L_deriv s).const_mul (P t))) (by
      intro s hs
      rw [sub_nonneg, ← mul_div_assoc]
      have := P_pos s
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right (pc s hs).1 (sq_nonneg s)])
    simpa [Pi.sub_apply, L_zero] using hv

private lemma seam_deriv (x : ℝ) : HasDerivAt seam
    (Real.exp x ^ 3 / (2 * P (Real.exp x) * L (Real.exp x))) x := by
  have h := ((L_deriv _).comp x (Real.hasDerivAt_exp x)).log (L_pos (Real.exp_pos x)).ne'
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma negative (x : ℝ) (hx : x ≤ 0) :
    3 ≤ deriv seam x ∧ deriv seam x ≤ 6 ∧
      |seam x - 3 * x| + |x| * |deriv seam x - 3| ≤ Real.log 6 + 6 := by
  let t := Real.exp x
  have ht : 0 < t := Real.exp_pos x
  have ht' : t ≤ 1 := Real.exp_le_one_iff.mpr hx
  have hp := P_pos t
  have hp₁ : 1 / 2 ≤ P t := by unfold P; nlinarith [sq_nonneg (t - 1)]
  have hl := L_pos ht
  obtain ⟨hle, hge⟩ := L_small ht ht'
  have he : deriv seam x = t ^ 3 / (2 * P t * L t) := (seam_deriv x).deriv
  have ha : 3 ≤ deriv seam x := by rw [he, le_div_iff₀ (by positivity)]; linarith
  have hb : deriv seam x ≤ 3 / P t := by rw [he]; field_simp; linarith
  have hb₁ : deriv seam x ≤ 6 := hb.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hb₂ : deriv seam x ≤ 3 + 6 * t := by
    refine hb.trans ((div_le_iff₀ hp).mpr ?_)
    have h₁ := mul_le_mul_of_nonneg_left hp₁ ht.le
    unfold P at *
    nlinarith
  have hs : |seam x - 3 * x| ≤ Real.log 6 := by
    change |Real.log (L t) - 3 * x| ≤ _
    have h₁ := Real.log_le_log (by positivity) hle
    have h₂ := Real.log_le_log hl (show L t ≤ t ^ 3 from by nlinarith)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      show Real.log t = x from Real.log_exp _] at h₁
    rw [Real.log_pow, show Real.log t = x from Real.log_exp _] at h₂
    norm_num at h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)]⟩
  refine ⟨ha, hb₁, add_le_add hs ?_⟩
  have hxt : -x * t ≤ 1 := by
    have h := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at h
    apply (le_div_iff₀ ht).mp
    rw [one_div]
    linarith
  rw [abs_of_nonpos hx, abs_of_nonneg (sub_nonneg.mpr ha)]
  nlinarith

private lemma positive (x : ℝ) (hx : 0 ≤ x) :
    1 / 6 ≤ deriv seam x ∧ deriv seam x ≤ 8 ∧
      |seam x - x| + |x| * |deriv seam x - 1| ≤ 170 := by
  let t := Real.exp x
  have ht : 0 < t := Real.exp_pos x
  have ht₁ : 1 ≤ t := Real.one_le_exp_iff.mpr hx
  have hxt : x ≤ t := by linarith [show x + 1 ≤ t from Real.add_one_le_exp x]
  have hx₂ : x ^ 2 ≤ 4 * t := by
    have ha := Real.add_one_le_exp (x / 2)
    have hb : Real.exp (x / 2) ^ 2 = t := by
      rw [sq, ← Real.exp_add, add_halves]
    nlinarith [Real.exp_pos (x / 2)]
  have hp := P_pos t
  have hp₁ : 1 / 2 ≤ P t := by unfold P; nlinarith [sq_nonneg (t - 1)]
  have hp₂ : t ^ 2 / 4 ≤ P t := by unfold P; nlinarith [sq_nonneg (t - 2)]
  have hp₃ : P t ≤ t ^ 2 := by unfold P; nlinarith
  have hl := L_pos ht
  have hlo : t - 3 / 4 ≤ L t := by
    have h := Real.log_le_log (by norm_num) hp₁
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    unfold L
    linarith [Real.log_two_lt_d9]
  have hup : L t ≤ t + 2 * x := by
    have h := Real.log_le_log hp hp₃
    rw [Real.log_pow, show Real.log t = x from Real.log_exp _] at h
    norm_num at h
    unfold L
    linarith
  have hl₁ : t / 4 ≤ L t := by linarith
  have hl₂ : L t ≤ 3 * t := by linarith
  have hD : t ^ 3 / 8 ≤ 2 * P t * L t := by
    nlinarith [mul_le_mul hp₂ hl₁ (by positivity) hp.le]
  have hD' : 2 * P t * L t ≤ 6 * t ^ 3 := by
    nlinarith [mul_le_mul hp₃ hl₂ hl.le (sq_nonneg t)]
  have he : deriv seam x = t ^ 3 / (2 * P t * L t) := (seam_deriv x).deriv
  refine ⟨by rw [he, le_div_iff₀ (by positivity)]; linarith,
    by rw [he, div_le_iff₀ (by positivity)]; linarith, ?_⟩
  have hs : |seam x - x| ≤ 4 := by
    change |Real.log (L t) - x| ≤ _
    have h₁ := Real.log_le_log (by positivity) hl₁
    have h₂ := Real.log_le_log hl hl₂
    rw [Real.log_div ht.ne' (by norm_num), show Real.log t = x from Real.log_exp _] at h₁
    rw [Real.log_mul (by norm_num) ht.ne', show Real.log t = x from Real.log_exp _] at h₂
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have herr : |t ^ 3 - 2 * P t * L t| ≤ (4 + 4 * x) * t ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hlo hp.le
    have h₂ := mul_le_mul_of_nonneg_left hup hp.le
    have h₃ := mul_le_mul_of_nonneg_right hp₃ hx
    unfold P at *
    exact abs_le.mpr ⟨by nlinarith, by nlinarith [mul_nonneg hx (sq_nonneg t)]⟩
  have hb : t * |deriv seam x - 1| ≤ 32 + 32 * x := by
    rw [he, div_sub_one (by positivity), abs_div,
      abs_of_pos (by positivity : 0 < 2 * P t * L t), ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left herr ht.le,
      mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 32 + 32 * x)]
  rw [abs_of_nonneg hx]
  have hd : x * |deriv seam x - 1| ≤ 160 := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith [mul_le_mul_of_nonneg_left hb hx]
  linarith

/-- The real trace map is differentiable and onto with derivative in `[1/6, 8]`. For `l = 3`
when `x < 0` and `l = 1` otherwise, `|seam x - l * x| + |x| * |deriv seam x - l|` is bounded
on the line. -/
theorem seam_bounds : Differentiable ℝ seam ∧ Function.Surjective seam ∧
    (∀ x, 1 / 6 ≤ deriv seam x) ∧ (∀ x, deriv seam x ≤ 8) ∧
    ∃ C : ℝ, ∀ x, let l : ℝ := if x < 0 then 3 else 1
                 |seam x - l * x| + |x| * |deriv seam x - l| ≤ C := by
  have hd : Differentiable ℝ seam := fun x => (seam_deriv x).differentiableAt
  have hb : ∀ x, 1 / 6 ≤ deriv seam x := by
    intro x
    rcases le_total 0 x with h | h
    · exact (positive _ h).1
    · exact le_trans (by norm_num) (negative _ h).1
  have hf : Monotone (fun x => seam x - x / 6) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => deriv seam x - 1 / 6)
      (fun x => (hd x).hasDerivAt.sub ((hasDerivAt_id' x).div_const 6))
    exact fun x => sub_nonneg.mpr (hb x)
  refine ⟨hd, hd.continuous.surjective ?_ ?_, hb, ?_, 170, ?_⟩
  · refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (6 * (b - seam 0))] with x h hx
    have := hf h
    dsimp at this
    linarith
  · refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [eventually_le_atBot 0, eventually_le_atBot (6 * (b - seam 0))] with x h hx
    have := hf h
    dsimp at this
    linarith
  · intro x
    rcases le_total 0 x with h | h
    · exact (positive _ h).2.1
    · exact (negative _ h).2.1.trans (by norm_num)
  · intro x
    by_cases h : x < 0
    · simp only [ite_eq_left h]
      linarith [(negative x h.le).2.2, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
    · simp only [ite_eq_right h, one_mul]
      exact (positive x (le_of_not_gt h)).2.2

/-- The real trace change is continuously differentiable on the line. -/
theorem seam_smooth : ContDiff ℝ 1 seam := by
  unfold seam
  have hp : ContDiff ℝ 1 (fun x => 1 - Real.exp x + Real.exp x ^ 2 / 2) := by fun_prop
  exact (Real.contDiff_exp.add (hp.log fun x => (P_pos (Real.exp x)).ne')).log fun x =>
    (L_pos (Real.exp_pos x)).ne'

private def poly (w : ℂ) := 1 - w + w ^ 2 / 2

private def change (z : ℂ) := log (exp z + log (poly (exp z)))

private lemma poly_real (x : ℝ) : poly (exp x) = ↑(P (Real.exp x)) := by
  simp [poly, P, ofReal_exp]

private lemma inner_real (x : ℝ) : exp x + log (poly (exp x)) = ↑(L (Real.exp x)) := by
  rw [poly_real, ← ofReal_log (P_pos _).le]
  simp [L, ofReal_exp]

private lemma change_real (x : ℝ) : change x = ↑(seam x) := by
  rw [change, inner_real, ← ofReal_log (L_pos (Real.exp_pos x)).le]
  rfl

private lemma analytic_change (x : ℝ) : AnalyticAt ℂ change x := by
  have he : AnalyticAt ℂ exp x := analyticAt_cexp
  have hp : AnalyticAt ℂ (fun z => poly (exp z)) x :=
    (analyticAt_const.sub he).add ((he.pow 2).div analyticAt_const (by norm_num))
  have h₁ : poly (exp x) ∈ slitPlane := by
    rw [poly_real, mem_slitPlane_iff]
    exact Or.inl (P_pos _)
  have h₂ : exp x + log (poly (exp x)) ∈ slitPlane := by
    rw [inner_real, mem_slitPlane_iff]
    exact Or.inl (L_pos (Real.exp_pos x))
  exact (he.add (hp.clog h₁)).clog h₂

/-- The two model functions agree under the real identification. -/
theorem match_models (x : ℝ) : upper x = lower (seam x) := by
  have h : exp (seam x) = exp x + log (poly (exp x)) := by
    rw [inner_real, ← ofReal_exp]
    exact congrArg ofReal (Real.exp_log (L_pos (Real.exp_pos x)))
  change poly (exp x) * exp (exp x) = exp (exp (seam x))
  have hp : poly (exp x) ≠ 0 := by rw [poly_real]; exact ofReal_ne_zero.mpr (P_pos _).ne'
  rw [h, exp_add, exp_log hp, mul_comm]

private lemma change_deriv (x : ℝ) : deriv change x = ↑(deriv seam x) := by
  have h := (analytic_change x).differentiableAt.hasDerivAt.comp_ofReal
  have he : (fun t : ℝ => change t) = fun t => (seam t : ℂ) := funext change_real
  rw [he] at h
  exact h.unique (seam_bounds.1 x).hasDerivAt.ofReal_comp

private lemma respects_side (x : ℝ) : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < (change z).im ↔ 0 < z.im := by
  have hd : 0 < deriv seam x := lt_of_lt_of_le (by norm_num) (seam_bounds.2.2.1 x)
  have hf := (analytic_change x).hasStrictDerivAt.hasStrictFDerivAt
  have ht : Tendsto (fun z : ℂ => (z, (z.re : ℂ))) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ), (x : ℂ))) :=
    tendsto_id.prodMk_nhds ((continuous_ofReal.comp continuous_re).tendsto _)
  filter_upwards [ht.eventually (hf.isLittleO.def (half_pos hd))] with z hz
  change ‖change z - change z.re - (z - z.re) * deriv change x‖ ≤
    deriv seam x / 2 * ‖z - z.re‖ at hz
  rw [change_deriv, change_real, show z - z.re = (z.im : ℂ) * I by
    linear_combination -(re_add_im z), norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at hz
  have hi := (abs_im_le_norm _).trans hz
  simp only [sub_im, ofReal_im, sub_zero, mul_im, ofReal_re, mul_zero, zero_add, I_re, I_im,
    add_zero, mul_one] at hi
  obtain ⟨ha, hb⟩ := abs_le.mp hi
  rcases le_or_gt z.im 0 with h | h
  · rw [abs_of_nonpos h] at hb
    exact iff_of_false (not_lt.mpr (by nlinarith)) (not_lt.mpr h)
  · rw [abs_of_pos h] at ha
    exact iff_of_true (by nlinarith) h

/-- At each real point the analytic continuation of the trace is a chart for the two
half-planes, with analytic inverse and nonzero complex derivative throughout its source. -/
theorem seam_chart (x : ℝ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, Chart seam e ∧ (x : ℂ) ∈ e.source := by
  have hd (t : ℝ) : 0 < deriv seam t := lt_of_lt_of_le (by norm_num) (seam_bounds.2.2.1 t)
  let φ := StrictMono.orderIsoOfSurjective seam (strictMono_of_deriv_pos hd) seam_bounds.2.1
  have hn : deriv change x ≠ 0 := by rw [change_deriv]; exact ofReal_ne_zero.mpr (hd x).ne'
  have ha := analytic_change x
  let e := (ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hn).toOpenPartialHomeomorph change
  have hx : (x : ℂ) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hi : AnalyticAt ℂ e.symm (change x) := ha.analyticAt_localInverse hn
  have hpre : ContinuousAt (fun z => (φ.symm (change z).re : ℂ)) (x : ℂ) :=
    continuous_ofReal.continuousAt.comp (φ.symm.continuous.continuousAt.comp
      (continuous_re.continuousAt.comp ha.continuousAt))
  have hmem : (φ.symm (change x).re : ℂ) ∈ e.source := by
    rw [change_real, ofReal_re, show seam x = φ x from rfl, φ.symm_apply_apply]
    exact hx
  have hgood : ∀ᶠ z in 𝓝 (x : ℂ), AnalyticAt ℂ change z ∧
      AnalyticAt ℂ e.symm (change z) ∧ deriv change z ≠ 0 ∧
      (0 < (change z).im ↔ 0 < z.im) ∧ (φ.symm (change z).re : ℂ) ∈ e.source :=
    ha.eventually_analyticAt.and ((ha.continuousAt.tendsto.eventually hi.eventually_analyticAt).and
      ((ha.deriv.continuousAt.eventually_ne hn).and ((respects_side x).and
        (hpre.tendsto.eventually (e.open_source.eventually_mem hmem)))))
  obtain ⟨S, hS, ho, hs⟩ := _root_.mem_nhds_iff.mp hgood
  let u := e.restrOpen S ho
  have hu : (u : ℂ → ℂ) = change := rfl
  refine ⟨u, ⟨fun z hz => (hS hz.2).1, ?_, fun z hz => (hS hz.2).2.2.1,
    fun z hz => (hS hz.2).2.2.2.1, fun t _ => change_real t, ?_⟩, hx, hs⟩
  · intro w hw
    have hv := (hS (u.map_target hw).2).2.1
    rw [← hu, u.right_inv hw] at hv
    exact hv
  · intro t ht
    have hv := u.map_target ht
    have ht' := (hS hv.2).2.2.2.2
    rw [← hu, u.right_inv ht, ofReal_re, show seam t = φ t from rfl, φ.symm_apply_apply] at ht'
    have heq : u.symm (seam t) = (t : ℂ) := e.injOn hv.1 ht'
      ((u.right_inv ht).trans (change_real t).symm)
    exact heq ▸ hv

end MathlibExt.Analysis.BankLaine

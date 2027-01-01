/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import MathlibExt.Probability.Distributions.Gumbel
public import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF
import Mathlib.Tactic

/-!
# Identifying iid random utility noise from three alternatives

We keep one alternative's utility as the baseline. Shifting the other two utilities varies
both thresholds for the pair of differences with the same baseline shock.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace ProbabilityTheory.RandomUtility

private abbrev triple (μ : Measure ℝ) := μ.prod (μ.prod μ)
private abbrev gaps (p : ℝ × ℝ × ℝ) := (p.2.1 - p.1, p.2.2 - p.1)
private abbrev law (μ : Measure ℝ) := (triple μ).map gaps
private abbrev win (a b : ℝ) := {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1 + a ∧ p.2.2 ≤ p.1 + b}
private instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ) :=
  Measure.isProbabilityMeasure_map_iff (by fun_prop) |>.2 inferInstance

private lemma orthant (μ : Measure ℝ) (a b : ℝ) : law μ (Iic a ×ˢ Iic b) = triple μ (win a b) := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  congr 1; ext; exact and_congr (sub_le_iff_le_add'.trans (by rw [add_comm]))
    (sub_le_iff_le_add'.trans (by rw [add_comm]))

private lemma orthant_ext (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (h : ∀ a b : ℝ, μ (Iic a ×ˢ Iic b) = ν (Iic a ×ˢ Iic b)) : μ = ν := by
  have left (ρ : Measure (ℝ × ℝ)) (T : Set ℝ) (S : Set ℝ) (hs : MeasurableSet S) :
      ((ρ.restrict (Prod.snd ⁻¹' T)).map Prod.fst) S = ρ (S ×ˢ T) := by
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]; rfl
  have right (ρ : Measure (ℝ × ℝ)) (S : Set ℝ) (T : Set ℝ) (ht : MeasurableSet T) :
      ((ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd) T = ρ (S ×ˢ T) := by
    rw [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht)]
    congr 1; ext; exact and_comm
  apply Measure.ext_prod; intro S T hs ht
  rw [← right μ S T ht, ← right ν S T ht]; congr 1; apply Measure.ext_of_Iic; intro b
  rw [right _ _ _ measurableSet_Iic, right _ _ _ measurableSet_Iic,
    ← left _ _ _ hs, ← left _ _ _ hs]
  congr 1; apply Measure.ext_of_Iic; intro a; simpa only [left _ _ _ measurableSet_Iic] using h a b

private def wave (s t : ℝ) (p : ℝ × ℝ) := Complex.exp (((s : ℂ) * p.1 + t * p.2) * I)
private lemma transform (μ : Measure ℝ) [IsProbabilityMeasure μ] (s t : ℝ) :
    ∫ z, wave s t z ∂law μ = charFun μ (-(s + t)) * (charFun μ s * charFun μ t) := by
  rw [MeasureTheory.integral_map (by fun_prop) (by unfold wave; fun_prop)]
  let e (u x : ℝ) := Complex.exp ((u : ℂ) * x * I)
  have key (p : ℝ × ℝ × ℝ) : wave s t (gaps p) = e (-(s + t)) p.1 * (e s p.2.1 * e t p.2.2) := by
    simp only [wave, e, ← Complex.exp_add]; push_cast; ring_nf
  simp_rw [key]; rw [integral_prod_mul (e _) (fun z : ℝ × ℝ ↦ e s z.1 * e t z.2),
    integral_prod_mul (e s) (e t)]; simp only [charFun_apply_real, e]

-- A continuous character is differentiable: averaging it over a translated interval
-- expresses it as a difference of two primitives divided by a nonzero constant.
private lemma linear_phase {r : ℝ → ℂ} (hr : Continuous r) (one : r 0 = 1)
    (mul : ∀ x y, r (x + y) = r x * r y) (unit : ‖r 1‖ = 1) :
    ∃ c : ℝ, ∀ x : ℝ, r x = Complex.exp (c * (x : ℂ) * I) := by
  let F (x : ℝ) := ∫ s in (0 : ℝ)..x, r s
  have dF (x : ℝ) : HasDerivAt F (r x) x := intervalIntegral.integral_hasDerivAt_right
    (hr.intervalIntegrable ..) hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt
  obtain ⟨a, ha⟩ : ∃ a, F a ≠ 0 := by
    by_contra! h
    have z : F = fun _ ↦ 0 := funext h
    have d := (dF 0).deriv; rw [z, deriv_const, one] at d; exact zero_ne_one d
  have rep : r = fun x ↦ (F (x + a) - F x) / F a := by
    funext x; apply (eq_div_iff ha).2; apply eq_sub_iff_add_eq.2
    rw [show r x * F a = ∫ u in x..x + a, r u by
      dsimp [F]; rw [← intervalIntegral.integral_const_mul]; simp_rw [← mul]
      rw [intervalIntegral.integral_comp_add_left, add_zero]]
    rw [add_comm]; exact intervalIntegral.integral_add_adjacent_intervals (hr.intervalIntegrable ..)
      (hr.intervalIntegrable ..)
  let d := (r a - 1) / F a
  have dr (x : ℝ) : HasDerivAt r (r x * d) x := by
    have h := (((dF (x + a)).scomp x ((hasDerivAt_id x).add_const a)).sub (dF x)).mul_const (F a)⁻¹
    convert h using 1
    · funext u; exact (congrFun rep u).trans (div_eq_mul_inv ..)
    · simp [d, mul, div_eq_mul_inv]; ring
  have flat (x : ℝ) : HasDerivAt (fun u : ℝ ↦ r u * Complex.exp (-((u : ℂ) * d))) 0 x := by
    have dc : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x := (hasDerivAt_id (x : ℂ)).comp_ofReal
    convert (dr x).mul (((dc.mul_const d).neg).cexp) using 1; simp; ring
  have eq (x : ℝ) : r x = Complex.exp ((x : ℂ) * d) := by
    have e := is_const_of_deriv_eq_zero (fun u ↦ (flat u).differentiableAt)
      (fun u ↦ (flat u).deriv) x 0
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      mul_one, one, Complex.exp_neg] at e
    have q : r x / Complex.exp ((x : ℂ) * d) = 1 := by simpa [div_eq_mul_inv] using e
    simpa only [one_mul] using (div_eq_iff (Complex.exp_ne_zero _)).1 q
  have re : d.re = 0 := by simpa [eq, Complex.norm_exp] using unit
  refine ⟨d.im, fun x ↦ ?_⟩; rw [eq]; congr 1
  conv_lhs => rw [← Complex.re_add_im d, re]; simp
  ring

private lemma identify (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (nz : ∀ t, charFun ν t ≠ 0) (h : law μ = law ν) : ∃ c : ℝ, μ = ν.map (· + c) := by
  have bis (s t : ℝ) := (transform μ s t).symm.trans ((congrArg (fun ρ : Measure (ℝ × ℝ) ↦
    ∫ z, wave s t z ∂ρ) h).trans (transform ν s t))
  have diag (s : ℝ) : charFun μ (-s) * charFun μ s = charFun ν (-s) * charFun ν s := by
    simpa using bis s 0
  have hn (s : ℝ) : charFun μ s ≠ 0 := by
    intro e; have b := diag s; rw [e, mul_zero] at b; exact (mul_ne_zero (nz _) (nz _)) b.symm
  let r (s : ℝ) := charFun μ s / charFun ν s
  have mult (s t : ℝ) : r (s + t) = r s * r t := by
    dsimp [r]; field_simp [nz]; apply mul_left_cancel₀ (hn (-(s + t)))
    linear_combination (diag (s + t)) * (charFun ν s * charFun ν t) - (bis s t) * charFun ν (s + t)
  have norm_one : ‖r 1‖ = 1 := by
    have e := congrArg norm (diag 1); simp only [charFun_neg, norm_mul, norm_conj] at e
    rw [show r 1 = _ from rfl, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (nz 1))]
    nlinarith [norm_nonneg (charFun μ 1), norm_nonneg (charFun ν 1)]
  obtain ⟨c, hc⟩ := linear_phase (r := r) (continuous_charFun.div continuous_charFun nz)
    (by simp [r]) mult norm_one
  refine ⟨c, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have e := (div_eq_iff (nz t)).1 (hc t)
  rw [charFun_map_add_const]
  simpa [Real.inner_apply, mul_comm, mul_left_comm, mul_assoc] using e

private lemma win_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) :
    (triple μ).real (win a b) = ∫ x, cdf μ (x + a) * cdf μ (x + b) ∂μ := by
  have ms : MeasurableSet (win a b) :=
    (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.add_const a)).inter
    (measurableSet_le (measurable_snd.comp measurable_snd) (measurable_fst.add_const b))
  rw [measureReal_def, Measure.prod_apply ms, ← integral_toReal
    (measurable_measure_prodMk_left ms).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  congr with x
  change ((μ.prod μ) (Iic (x + a) ×ˢ Iic (x + b))).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul, cdf_eq_real, cdf_eq_real]; rfl

private lemma translated (μ : Measure ℝ) [IsProbabilityMeasure μ] (c a b : ℝ) :
    (triple (μ.map (· + c))).real (win a b) = (triple μ).real (win a b) := by
  have : IsProbabilityMeasure (μ.map (· + c)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have dist (x : ℝ) : cdf (μ.map (· + c)) x = cdf μ (x - c) := by
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 2; ext z; exact le_sub_iff_add_le.symm
  rw [win_integral, win_integral]; simp_rw [dist]
  have cm := (cdf μ).mono.measurable
  have mf : Measurable (fun x : ℝ ↦ cdf μ (x + a - c) * cdf μ (x + b - c)) :=
    (cm.comp ((measurable_id.add_const a).sub_const c)).mul
      (cm.comp ((measurable_id.add_const b).sub_const c))
  rw [integral_map (by fun_prop) mf.aestronglyMeasurable]
  congr with x; ring_nf

/-- **Identification from three-alternative choices.** With independent, identically distributed
real shocks, observe whether the baseline beats both competitors, for every pair of utility
advantages $a,b$. If one candidate shock law has a nowhere-zero characteristic function, the
two candidates give identical probabilities exactly when one is a translate of the other.
Winning here means a weak comparison with both opponents; no continuity is assumed of the
other law and no moments are required.

Source: I. Kotlarski, [*On characterizing the gamma and the normal distribution*, Lemma 1,
(6)–(7), pp. 70–72](https://msp.org/pjm/1967/20-1/pjm-v20-n1-p08-s.pdf#page=3), identifies the three independent component laws up to location
from their two common-baseline differences when the joint characteristic function never
vanishes. Here the three laws within each model are identical and the observations are weak
win probabilities at all pairs of thresholds. -/
public theorem threeWay_eq_iff_translate (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (nz : ∀ t, charFun ν t ≠ 0) :
    (∀ a b : ℝ, (μ.prod (μ.prod μ)).real {p | p.2.1 ≤ p.1 + a ∧ p.2.2 ≤ p.1 + b} =
      (ν.prod (ν.prod ν)).real {p | p.2.1 ≤ p.1 + a ∧ p.2.2 ≤ p.1 + b}) ↔
      ∃ c : ℝ, μ = ν.map (· + c) := by
  constructor
  · intro h; apply identify μ ν nz; apply orthant_ext; intro a b; rw [orthant, orthant]
    exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1 (h a b)
  · rintro ⟨c, rfl⟩; exact translated ν c

private abbrev E := expMeasure 1
private instance : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure one_pos
private lemma aeE : ∀ᵐ x ∂E, 0 < x := by
  rw [ae_iff]; apply (measureReal_eq_zero_iff (measure_ne_top _ _)).1
  simpa using (measureReal_le_of_hasLaw_expMeasure one_pos (HasLaw.id (μ := E)) (le_refl (0 : ℝ)))
private abbrev draw (m β x : ℝ) := m - β * Real.log x
/-- **Gumbel location-scale law.** With positive scale $β$, this is the law of $m-β\log E$
for a unit-rate exponential clock $E$. The definition is the same pushforward at other
scales: zero gives the constant $m$, and negating a scale reflects the law about $m$.

Source: I. A. M. Huijben et al., *A Review of the Gumbel-max Trick and its Extensions*,
[§4.1.2, p. 6](https://arxiv.org/pdf/2110.01515v2#page=6), for the negative logarithm
of the exponential variable and its Gumbel law. The location-scale parametrization is used here. -/
@[expose] public def _root_.ProbabilityTheory.gumbelMeasure (m β : ℝ) : Measure ℝ :=
  (expMeasure 1).map (fun x ↦ m - β * Real.log x)
private abbrev G := gumbelMeasure
private lemma draw_map (m β : ℝ) : G m β = E.map (draw m β) := rfl
public instance (m β : ℝ) : IsProbabilityMeasure (gumbelMeasure m β) :=
  (Measure.isProbabilityMeasure_map_iff (μ := E) (f := draw m β) (by fun_prop)).2 inferInstance

private lemma cdf_G (m : ℝ) {β : ℝ} (hb : 0 < β) (x : ℝ) : cdf (G m β) x = gumbelCDF m β x := by
  let u := Real.exp (-(x - m) / β)
  have pre : draw m β ⁻¹' Iic x =ᵐ[E] Ici u := by
    filter_upwards [aeE] with s hs
    change m - β * Real.log s ≤ x ↔ u ≤ s
    dsimp only [u]; rw [← Real.le_log_iff_exp_le hs, div_le_iff₀ hb]
    constructor <;> intro h <;> nlinarith
  have : NullSingletonClass E := by unfold E expMeasure gammaMeasure; infer_instance
  rw [cdf_eq_real, measureReal_def, draw_map, Measure.map_apply (by fun_prop) measurableSet_Iic,
    measure_congr pre,
    ← measure_congr (Ioi_ae_eq_Ici (μ := E)), ← measureReal_def, ← compl_Iic,
    measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
  simp [u, gumbelCDF, (Real.exp_pos _).le]

private lemma cf0 (β t : ℝ) : charFun (G 0 β) t = Complex.Gamma (1 - (β : ℂ) * t * I) := by
  let s : ℂ := 1 - (β : ℂ) * t * I
  have re : 0 < s.re := by simp [s]
  change charFun (G 0 β) t = Complex.Gamma s
  rw [charFun_apply_real, draw_map, integral_map (by fun_prop) (by fun_prop),
    Complex.Gamma_eq_integral re,
    Complex.GammaIntegral, show E = gammaMeasure 1 1 from rfl,
    integral_gammaMeasure_eq_integral_smul]
  let f (u : ℝ) := (Real.exp (-u) : ℂ) * Complex.exp ((t : ℂ) * (draw 0 β u) * I)
  have val (u : ℝ) : (gammaPDF 1 1 u).toReal • Complex.exp ((t : ℂ) * (draw 0 β u) * I) =
      (Ici 0).indicator f u := by
    by_cases h : 0 ≤ u
    · rw [indicator_of_mem h, gammaPDF_of_nonneg h, ENNReal.toReal_ofReal (by positivity),
        Complex.real_smul]
      simp [f]
    · simp [gammaPDF_of_neg (lt_of_not_ge h), indicator_of_notMem (show u ∉ Ici 0 from h)]
  simp_rw [val]; rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi; intro u hu
  have hn : (u : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  simp only [f, s, draw, Complex.ofReal_neg, Complex.ofReal_mul,
    zero_sub, sub_sub_cancel_left, Complex.cpow_def_of_ne_zero hn,
    ← Complex.ofReal_log (le_of_lt hu),
    Complex.ofReal_exp]; ring_nf

private lemma shift_G (m c β : ℝ) : (G m β).map (· + c) = G (m + c) β := by
  rw [draw_map m β, draw_map (m + c) β,
    Measure.map_map (by fun_prop) (by fun_prop : Measurable (draw m β))]
  congr 1; ext; dsimp [draw]; ring

/-- **Distribution function of Gumbel noise.** At positive scale, the CDF of the negative-log
exponential construction is $\exp(-\exp(-(x-m)/β))$ at every real $x$.

Source: Huijben et al., *A Review of the Gumbel-max Trick and its Extensions*,
[§4.1.2, p. 6](https://arxiv.org/pdf/2110.01515v2#page=6), for the exponential-clock
representation. The CDF uses the existing location-scale convention. -/
public theorem cdf_gumbelMeasure (m : ℝ) {β : ℝ} (hb : 0 < β) (x : ℝ) :
    cdf (gumbelMeasure m β) x = gumbelCDF m β x := cdf_G m hb x

/-- **Characteristic function of Gumbel noise.** At frequency $t$ the characteristic function
of $m-β\log E$ is $e^{imt}\Gamma(1-iβt)$, in particular it has no real zeros.

Sources:
- D. McFadden, [*Conditional Logit Analysis of Qualitative Choice Behavior*, Lemma 1, footnote on p. 111](https://eml.berkeley.edu/reprints/mcfadden/zarembka.pdf#page=7), notes the Gamma transform in the standard extreme-value model. Here the convention is positive Fourier sign and the shift and real scale are explicit.
- I. A. M. Huijben et al., [*A Review of the Gumbel-max Trick and its Extensions*, §4.1.2](https://arxiv.org/pdf/2110.01515v2#page=6), for the negative-log exponential representation. -/
public theorem charFun_gumbelMeasure (m β t : ℝ) : charFun (gumbelMeasure m β) t =
    Complex.Gamma (1 - (β : ℂ) * t * I) * Complex.exp ((m : ℂ) * t * I) := by
  have e := shift_G 0 m β; rw [zero_add] at e
  change charFun (G m β) t = _; rw [← e, charFun_map_add_const, cf0]
  simp [mul_comm]

private lemma Gwin (m : ℝ) {β : ℝ} (hb : 0 < β) (a b : ℝ) :
    (triple (G m β)).real (win a b) = (1 + Real.exp (-a / β) + Real.exp (-b / β))⁻¹ := by
  rw [win_integral]; simp_rw [cdf_G m hb]
  rw [draw_map, integral_map (by fun_prop) (by unfold gumbelCDF; fun_prop),
    integral_expMeasure_eq_setIntegral one_pos]
  let q := 1 + Real.exp (-a / β) + Real.exp (-b / β)
  have hp : 0 < q := by dsimp [q]; positivity
  have c (x : ℝ) (hx : 0 < x) (s : ℝ) : gumbelCDF m β (draw m β x + s) =
      Real.exp (-(x * Real.exp (-s / β))) := by
    rw [gumbelCDF, show -(draw m β x + s - m) / β = Real.log x + (-s / β) by
      dsimp [draw]; field_simp; ring,
      Real.exp_add, Real.exp_log hx]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦ Real.exp (-q * x)) (fun x hx ↦ by
    simp only [one_mul, c x hx, ← Real.exp_add]; dsimp [q]; congr 1; ring),
    integral_exp_mul_Ioi (neg_lt_zero.2 hp)]
  change - Real.exp (-q * 0) / -q = q⁻¹; simp [one_div]

/-- **Yellott's three-alternative characterization.** Let three independent shocks have a
common probability law on the real line. Fix a positive scale $β$. The baseline alternative
beats its two competitors with probability $1/(1+e^{-a/β}+e^{-b/β})$ for every pair of utility
advantages $a,b$ if and only if the shock CDF is Gumbel with scale $β$ and some location.
Only comparisons for this one alternative are needed. The comparisons are weak; no density
or moment hypothesis is placed on the unknown shock law.

Sources:
- J. I. Yellott, *The relationship between Luce's Choice Axiom, Thurstone's Theory of Comparative Judgment, and the double exponential distribution* (1977), for the three-alternative characterization, as discussed by [Huijben et al., §4.3.1, p. 11](https://arxiv.org/pdf/2110.01515v2#page=11).
- D. McFadden, [*Conditional Logit Analysis of Qualitative Choice Behavior*, Lemma 1, (12)–(13), pp. 110–111](https://eml.berkeley.edu/reprints/mcfadden/zarembka.pdf#page=7), for the forward formula. Lemma 2 assumes all finite menus and translation completeness; it is not the converse with just three alternatives. -/
public theorem threeWay_logit_iff_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ] {β : ℝ}
    (hb : 0 < β) :
    (∀ a b : ℝ, (μ.prod (μ.prod μ)).real {p | p.2.1 ≤ p.1 + a ∧ p.2.2 ≤ p.1 + b} =
      (1 + Real.exp (-a / β) + Real.exp (-b / β))⁻¹) ↔ ∃ m : ℝ, ∀ x, cdf μ x = gumbelCDF m β x := by
  constructor
  · intro h
    have nz (t : ℝ) : charFun (G 0 β) t ≠ 0 :=
      (cf0 β t) ▸ Complex.Gamma_ne_zero_of_re_pos (by simp)
    obtain ⟨m, he⟩ := (threeWay_eq_iff_translate μ (G 0 β) nz).1 (fun a b ↦
      (h a b).trans (Gwin 0 hb a b).symm)
    rw [he, shift_G, zero_add]; exact ⟨m, cdf_G m hb⟩
  · rintro ⟨m, h⟩
    have eq : μ = G m β := Measure.eq_of_cdf _ _ (by
      ext x; exact (h x).trans (cdf_G m hb x).symm)
    rw [eq]; exact Gwin m hb

private lemma cdf_reflected {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    cdf (G 0 (-β)) x = 1 - Real.exp (-Real.exp (x / β)) := by
  have pre : draw 0 (-β) ⁻¹' Iic x =ᵐ[E] Iic (Real.exp (x / β)) := by
    filter_upwards [aeE] with s hs
    change 0 - -β * Real.log s ≤ x ↔ s ≤ Real.exp (x / β)
    rw [← Real.log_le_iff_le_exp hs, le_div_iff₀ hβ]; constructor <;> intro h <;> nlinarith
  rw [cdf_eq_real, measureReal_def, draw_map, Measure.map_apply (by fun_prop) measurableSet_Iic,
    measure_congr pre, ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
  simp [(Real.exp_pos _).le]

private lemma pair_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    (μ.prod μ).real {p | p.2 ≤ p.1 + a} = ∫ x, cdf μ (x + a) ∂μ := by
  rw [measureReal_def,
    Measure.prod_apply (measurableSet_le measurable_snd (measurable_fst.add_const a)),
    ← integral_toReal (measurable_measure_prodMk_left (measurableSet_le measurable_snd
      (measurable_fst.add_const a))).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  simp only [cdf_eq_real]; rfl

/-- **Pairwise logit does not identify Gumbel noise.** At every positive scale $β$, two independent
draws from the reflected location-zero Gumbel law give the exact binary logit probability at every
utility difference. Yet its CDF is not that of a Gumbel with scale $β$ at any location. Hence the
third alternative in the identification theorem cannot in general be dropped.

Source: J. I. Yellott, *The relationship between Luce's Choice Axiom, Thurstone's Theory
of Comparative Judgment, and the double exponential distribution* (1977), for the distinction
between pair and triple comparisons. [McFadden, Lemma 1, pp. 110–111](https://eml.berkeley.edu/reprints/mcfadden/zarembka.pdf#page=7), gives the
positive-scale binary probabilities. The reflected-law witness is verified explicitly here. -/
public theorem reflected_gumbel_binary_logit {β : ℝ} (hβ : 0 < β) :
    (∀ a : ℝ, ((gumbelMeasure 0 (-β)).prod (gumbelMeasure 0 (-β))).real {p | p.2 ≤ p.1 + a} =
      (1 + Real.exp (-a / β))⁻¹) ∧
      ¬ ∃ m : ℝ, ∀ x, cdf (gumbelMeasure 0 (-β)) x = gumbelCDF m β x := by
  constructor
  · intro a; rw [pair_integral]; simp_rw [cdf_reflected hβ]
    change (∫ x, 1 - Real.exp (-Real.exp ((x + a) / β)) ∂G 0 (-β)) = _
    rw [draw_map, integral_map (by fun_prop) (by fun_prop),
      integral_expMeasure_eq_setIntegral one_pos]
    let q := Real.exp (a / β)
    have hq : 0 < q := Real.exp_pos _
    have e (x : ℝ) (hx : 0 < x) : Real.exp ((draw 0 (-β) x + a) / β) = x * q := by
      rw [show (draw 0 (-β) x + a) / β = Real.log x + a / β by dsimp [draw]; field_simp; ring,
        Real.exp_add, Real.exp_log hx]
    have H (x : ℝ) (hx : x ∈ Ioi 0) :
        1 * Real.exp (-(1 * x)) * (1 - Real.exp (-Real.exp ((draw 0 (-β) x + a) / β))) =
        Real.exp ((-1) * x) - Real.exp ((-(1 + q)) * x) := by
      rw [e x hx]; simp only [one_mul, mul_sub, mul_one, neg_one_mul, ← Real.exp_add]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi H, integral_sub (integrableOn_exp_mul_Ioi
      (by norm_num : (-1 : ℝ) < 0) 0) (integrableOn_exp_mul_Ioi (by linarith : -(1 + q) < 0) 0),
      integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0),
      integral_exp_mul_Ioi (by linarith : -(1 + q) < 0)]
    rw [show - a / β = -(a / β) by ring, Real.exp_neg]
    change - Real.exp _ / -1 - -Real.exp _ / -(1 + q) = (1 + q⁻¹)⁻¹
    simp only [mul_zero, Real.exp_zero]; field_simp; ring
  · rintro ⟨m, h⟩
    let L := Real.log 2; let x := β * Real.log L
    have hl : 0 < L := Real.log_pos (by norm_num)
    have el : Real.exp L = 2 := Real.exp_log (by norm_num)
    have r1 : cdf (G 0 (-β)) x = 1 / 2 := by
      rw [cdf_reflected hβ, show x / β = Real.log L by dsimp [x]; field_simp,
        Real.exp_log hl, Real.exp_neg, el]; norm_num
    have r2 : cdf (G 0 (-β)) (x + β * L) = 3 / 4 := by
      rw [cdf_reflected hβ, show (x + β * L) / β = Real.log L + L by dsimp [x]; field_simp,
        Real.exp_add, Real.exp_log hl, el, show -(L * 2) = -(L + L) by ring,
        Real.exp_neg, Real.exp_add, el]; norm_num
    have sq : (gumbelCDF m β (x + β * L)) ^ 2 = gumbelCDF m β x := by
      unfold gumbelCDF
      rw [show -(x + β * L - m) / β = -(x - m) / β - L by field_simp; ring,
        Real.exp_sub, el, pow_two,
        ← Real.exp_add]; congr 1; ring
    rw [← h, ← h, r1, r2] at sq; norm_num at sq

end ProbabilityTheory.RandomUtility

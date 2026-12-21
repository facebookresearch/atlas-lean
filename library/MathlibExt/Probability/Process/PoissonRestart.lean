/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.SharpRestart
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
import all MathlibExt.Probability.Process.SharpRestart
import Mathlib.MeasureTheory.Integral.Layercake
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Mean first-passage time under Poisson resetting -/

public section

open MeasureTheory Set Filter Real
open scoped NNReal ENNReal

namespace ProbabilityTheory.Restart

local notation "T₊" => Ioi (0 : ℝ≥0∞)
local notation "R₊" => Ioi (0 : ℝ≥0)
local notation "Trial" => T₊ × R₊

private noncomputable def discount (r : ℝ) (u : ℝ≥0∞) : ℝ≥0∞ :=
  if u = ⊤ then 0 else ENNReal.ofReal (exp (-r * u.toReal))

private lemma discount_meas (r : ℝ) : Measurable (discount r) := by
  unfold discount
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  fun_prop

private lemma discounted_tail (r : ℝ) (hr : 0 < r) (u : ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), if ENNReal.ofReal t < u then ENNReal.ofReal (exp (-r * t)) else 0) =
      (1 - discount r u) / ENNReal.ofReal r := by
  have hpos (t : ℝ) : 0 ≤ exp (-r * t) := (exp_pos _).le
  have hint := exp_neg_integrableOn_Ioi 0 hr
  by_cases h : u = ⊤
  · subst u; simp only [ENNReal.ofReal_lt_top, ite_true, discount, tsub_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos),
      integral_exp_mul_Ioi (neg_lt_zero.mpr hr), mul_zero, exp_zero, neg_div_neg_eq,
      ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_one]
  · let z := u.toReal
    have hi : 0 ≤ z := ENNReal.toReal_nonneg
    have seteq : (Ioi (0 : ℝ)) ∩ {t | ENNReal.ofReal t < u} = Ioo 0 z := by
      ext t; by_cases ht : 0 < t
      · simp only [mem_inter_iff, mem_Ioi, mem_Ioo, mem_ofPred_eq, ht, true_and]
        exact ENNReal.ofReal_lt_iff_lt_toReal ht.le h
      · simp [ht]
    have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < u} :=
      measurableSet_lt (by fun_prop) measurable_const
    have e (t : ℝ) : (if ENNReal.ofReal t < u then ENNReal.ofReal (exp (-r * t)) else 0) =
        {t : ℝ | ENNReal.ofReal t < u}.indicator (fun x ↦ ENNReal.ofReal (exp (-r * x))) t := by
      by_cases ht : ENNReal.ofReal t < u <;> simp [Set.indicator, ht]
    simp_rw [e]
    rw [setLIntegral_indicator hm, inter_comm, seteq, ← ofReal_integral_eq_lintegral_ofReal
      (hint.mono_set Ioo_subset_Ioi_self) (ae_of_all _ hpos), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hi]
    rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hr.ne'), integral_exp,
      mul_zero, exp_zero, smul_eq_mul,
      show (-r)⁻¹ * (exp (-r * z) - 1) = (1 - exp (-r * z)) / r by ring,
      ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_sub _ (hpos z), ENNReal.ofReal_one,
      discount, ite_eq_right h]

-- Integrating the discount up to a random endpoint identifies the survival transform.
private lemma survival_transform (μ : Measure T₊) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-r * t)) * μ {u | ENNReal.ofReal t < u.val}) =
      (1 - ∫⁻ u, discount r u.val ∂μ) / ENNReal.ofReal r := by
  have hd : Measurable (fun u : T₊ ↦ discount r u.val) :=
    (discount_meas r).comp measurable_subtype_coe
  have hle (u : T₊) : discount r u.val ≤ 1 := by
    unfold discount; split; · simp
    exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hr.le) ENNReal.toReal_nonneg))
  have hf : (∫⁻ u, discount r u.val ∂μ) ≤ 1 := by simpa using lintegral_mono (μ := μ) hle
  let K (t : ℝ) (u : T₊) := if ENNReal.ofReal t < u.val then ENNReal.ofReal (exp (-r * t)) else 0
  have hK : Measurable (Function.uncurry K) := by
    apply Measurable.ite (measurableSet_lt (measurable_fst.ennreal_ofReal)
      (measurable_subtype_coe.comp measurable_snd)) _ measurable_const
    fun_prop
  have hleft (t : ℝ) : (∫⁻ u, K t u ∂μ) =
      ENNReal.ofReal (exp (-r * t)) * μ {u | ENNReal.ofReal t < u.val} := by
    rw [← lintegral_indicator_const (measurableSet_lt measurable_const measurable_subtype_coe)]
    apply lintegral_congr; intro u
    by_cases h : ENNReal.ofReal t < u.val <;> simp [K, Set.indicator, h]
  simp_rw [← hleft]; rw [lintegral_lintegral_swap hK.aemeasurable]
  simp_rw [show ∀ u : T₊, (∫⁻ t in Ioi (0 : ℝ), K t u) = _ from fun u ↦ discounted_tail r hr u.val,
    div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne'),
    lintegral_sub hd (hf.trans_lt ENNReal.one_lt_top).ne (ae_of_all _ hle)]; simp

-- Strict survival tails also work at atoms, since time is integrated against Lebesgue measure.
private lemma strict_layer {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω)
    {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    (∫⁻ ω, X ω ∂M) = ∫⁻ t in Ioi (0 : ℝ), M {ω | ENNReal.ofReal t < X ω} := by
  rw [lintegral_eq_lintegral_measure_ofReal_le M hX.aemeasurable]
  let atoms := {v : ℝ≥0∞ | M {ω | v ≤ X ω} ≠ M {ω | v < X ω}}
  have small : (ENNReal.toReal '' atoms).Countable :=
    (countable_meas_le_ne_meas_lt M X).image ENNReal.toReal
  have ha : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∉ ENNReal.toReal '' atoms :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using
      small.measure_zero (volume.restrict (Ioi (0 : ℝ))))
  apply lintegral_congr_ae
  filter_upwards [ha, ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht hp
  exact not_ne_iff.mp fun h ↦ ht ⟨ENNReal.ofReal t, h, ENNReal.toReal_ofReal (le_of_lt hp)⟩

private lemma one_trial (μ : Measure T₊) [IsProbabilityMeasure μ] (ν : ProbabilityMeasure R₊)
    {r : ℝ} (hr : 0 < r) (hclock : HasLaw (fun t : R₊ ↦ (t.val : ℝ)) (expMeasure r) ν.toMeasure) :
    let F := ∫⁻ u, discount r u.val ∂μ
    let L := μ.prod ν.toMeasure
    L win = F ∧
      (∫⁻ z : Trial, min z.1.val (z.2.val : ℝ≥0∞) ∂L) = (1 - F) / ENNReal.ofReal r := by
  intro F L
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : NullSingletonClass (expMeasure r) := by unfold expMeasure gammaMeasure; infer_instance
  have htail {t : ℝ} (ht : 0 ≤ t) : expMeasure r (Ioi t) = ENNReal.ofReal (exp (-r * t)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure r) (Ioi t))]
    change ENNReal.ofReal ((expMeasure r).real _) = _
    rw [expMeasure_real_Ioi_of_nonneg hr ht, neg_mul]
  constructor
  · rw [Measure.prod_apply win_meas]; apply lintegral_congr; intro u
    by_cases hu : u.val = ⊤
    · simp [win, hu, discount, Set.preimage]
    · have e : Prod.mk u ⁻¹' win = {t : R₊ | u.val.toReal ≤ (t.val : ℝ)} := by
        ext t; exact (ENNReal.toReal_le_toReal hu ENNReal.coe_ne_top).symm
      rw [e, hclock.measure_eq (p := fun x ↦ u.val.toReal ≤ x) measurableSet_Ici]
      change expMeasure r (Ici _) = _
      rw [← measure_congr Ioi_ae_eq_Ici, htail ENNReal.toReal_nonneg, discount, ite_eq_right hu]
  · rw [strict_layer L (by fun_prop)]
    calc _ = ∫⁻ t in Ioi (0 : ℝ),
             ENNReal.ofReal (exp (-r * t)) * μ {u | ENNReal.ofReal t < u.val} := by
           apply setLIntegral_congr_fun measurableSet_Ioi; intro t ht
           have e : {z : Trial | ENNReal.ofReal t < min z.1.val (z.2.val : ℝ≥0∞)} =
               {u : T₊ | ENNReal.ofReal t < u.val} ×ˢ {v : R₊ | t < (v.val : ℝ)} := by
             ext z; simp only [Set.mem_ofPred_eq, lt_min_iff, mem_prod]; apply and_congr_right
             intro _
             exact ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) ENNReal.coe_ne_top
           dsimp only [L]
           rw [e, Measure.prod_prod, hclock.measure_eq (p := fun x ↦ t < x) measurableSet_Ioi,
             show {x : ℝ | t < x} = Ioi t from rfl, htail (le_of_lt ht), mul_comm]
         _ = _ := survival_transform μ hr

private lemma combine_means {a b v : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) (hb0 : b ≠ 0)
    (hv : v ≠ 0) (hv' : v ≠ ⊤) :
    (1 - a) / v + (1 - a) * ((1 - b) / (v * b)) = (1 - a) / (v * b) := by
  have hb' := (hb.trans_lt ENNReal.one_lt_top).ne
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr
    ⟨(ENNReal.div_lt_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hv).ne,
      ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
        (ENNReal.div_lt_top (ENNReal.sub_ne_top ENNReal.one_ne_top) (mul_ne_zero hv hb0)).ne⟩)
    (ENNReal.div_lt_top (ENNReal.sub_ne_top ENNReal.one_ne_top) (mul_ne_zero hv hb0)).ne).mp
  rw [ENNReal.toReal_add (ENNReal.div_lt_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hv).ne
    (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
      (ENNReal.div_lt_top (ENNReal.sub_ne_top ENNReal.one_ne_top) (mul_ne_zero hv hb0)).ne)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le hb ENNReal.one_ne_top, ENNReal.toReal_one]
  field_simp [(ENNReal.toReal_pos hv hv').ne', (ENNReal.toReal_pos hb0 hb').ne']; ring

/-- **Mean first-passage time under Poisson resetting.**
Suppose the uninterrupted completion time $T$ is strictly positive, may be infinite, and has
positive probability of being finite from the reset state. Each restart begins a fresh independent
trial, with an exponential deadline of rate $r>0$ independent of the completion time.
Write $f=\mathbb E[e^{-rT};T<\infty]$ and let $q$ be the Laplace transform
at $r$ of the uninterrupted survival probability, both from the reset state. Then $0<f<1$ and
$q=(1-f)/r$. With identical restarts, the mean elapsed time equals the integral of the restarted
survival probability and is $q/(1-rq)=(1-f)/(rf)<\infty$. For an arbitrary initial completion
law with transform $f_0$, followed by the same restarts, the finite mean is $(1-f_0)/(rf)$.

Sources:
- M. R. Evans, S. N. Majumdar and G. Schehr, *Stochastic Resetting and Applications*,
  [§3.1, (3.4)–(3.6), pp. 19–20](https://arxiv.org/pdf/1910.07993#page=19),
  for the survival transforms with distinct initial and reset positions and the mean under restart.
- A. Pal and S. Reuveni, *First Passage Under Restart*,
  [p. 2, Eq. (3) and its exponential-clock specialization](https://arxiv.org/pdf/1607.06048#page=2),
  for the completion-transform formula. Infinite uninterrupted times contribute zero to the
  transform here. -/
theorem poisson_restart_mean {r : ℝ} (hr : 0 < r) (ν : ProbabilityMeasure R₊)
    (hclock : HasLaw (fun t : R₊ ↦ (t.val : ℝ)) (expMeasure r) ν.toMeasure)
    (μ μ₀ : Measure T₊) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    (hfin : 0 < μ {u | u.val < ⊤}) :
    let F := fun (η : Measure T₊) ↦ ∫⁻ u, if u.val = ⊤ then 0 else
      ENNReal.ofReal (exp (-r * u.val.toReal)) ∂η
    let v := ENNReal.ofReal r
    let q := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-r * t)) * μ {u | ENNReal.ofReal t < u.val}
    let M := Measure.infinitePi (fun _ : ℕ ↦ μ.prod ν.toMeasure)
    let V := ∫⁻ ω, elapsed ω ∂M
    let V₀ := ∫⁻ z : Trial × (ℕ → Trial), min z.1.1.val (z.1.2.val : ℝ≥0∞) +
      (if z.1.1.val ≤ (z.1.2.val : ℝ≥0∞) then 0 else elapsed z.2) ∂(μ₀.prod ν.toMeasure).prod M
    F μ ∈ Ioo 0 1 ∧ q = (1 - F μ) / v ∧
      V = (∫⁻ t in Ioi (0 : ℝ), M {ω | ENNReal.ofReal t < elapsed ω}) ∧
      V = q / (1 - v * q) ∧ V = (1 - F μ) / (v * F μ) ∧ V < ⊤ ∧
      V₀ = (1 - F μ₀) / (v * F μ) ∧ V₀ < ⊤ := by
  classical
  intro F v q M V V₀
  have hv : v ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hv' : v ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := one_trial μ ν hr hclock
  have h0 := one_trial μ₀ ν hr hclock
  have hf : 0 < F μ := by
    apply (lintegral_pos_iff_support ((discount_meas r).comp measurable_subtype_coe)).mpr
    apply hfin.trans_le (measure_mono ?_); intro u hu
    change discount r u.val ≠ 0
    rw [discount, ite_eq_right (ne_of_lt hu)]; exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have hle : F μ ≤ 1 := h1.1.symm.trans_le prob_le_one
  have hle₀ : F μ₀ ≤ 1 := h0.1.symm.trans_le prob_le_one
  have hpos : 0 < ∫⁻ z : Trial, min z.1.val (z.2.val : ℝ≥0∞) ∂μ.prod ν.toMeasure := by
    have he : Function.support (fun z : Trial ↦ min z.1.val (z.2.val : ℝ≥0∞)) = univ :=
      Set.eq_univ_of_forall fun z ↦ (lt_min z.1.property (ENNReal.coe_pos.mpr z.2.property)).ne'
    rw [lintegral_pos_iff_support (by fun_prop), he, measure_univ]; exact zero_lt_one
  have hlt : F μ < 1 := by
    by_contra! hn; have he := le_antisymm hle hn
    have hh : 0 < (1 - F μ) / v := hpos.trans_eq h1.2
    rw [he, tsub_self, ENNReal.zero_div] at hh; exact hh.false
  have hq : q = (1 - F μ) / v := survival_transform μ hr
  have hV := (sharp_restart_optimality μ hfin).1 ν
    ⟨hf.trans_eq h1.1.symm, h1.2.trans_lt
      (ENNReal.div_lt_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hv)⟩
  have hraw : V = (1 - F μ) / v / F μ := hV.1.trans (congrArg₂ (· / ·) h1.2 h1.1)
  have hfinal : V = (1 - F μ) / (v * F μ) := hraw.trans (by
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hv) (Or.inl hv'), mul_assoc])
  -- The initial trial has its own completion law. Only its failure triggers the iid future.
  have hfirst : V₀ = (1 - F μ₀) / v + (1 - F μ₀) * V := by
    let miss := winᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hm : Measurable miss := measurable_const.indicator win_meas.compl
    have he (z : Trial × (ℕ → Trial)) :
        (if z.1.1.val ≤ (z.1.2.val : ℝ≥0∞) then 0 else elapsed z.2) = miss z.1 * elapsed z.2 := by
      by_cases hz : z.1 ∈ win <;> simp only [miss, Set.indicator, mem_compl_iff, hz,
        not_true_eq_false, not_false_eq_true, ite_true, ite_false, zero_mul, one_mul] <;>
        first | exact ite_eq_left hz | exact ite_eq_right hz
    dsimp only [V₀]; simp_rw [he]; rw [lintegral_add_left (by fun_prop),
      lintegral_prod_mul hm.aemeasurable measurable_elapsed.aemeasurable,
      lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]; rw [h0.2]
    congr 2
    exact (lintegral_indicator_const win_meas.compl (1 : ℝ≥0∞)).trans (by
      rw [one_mul, prob_compl_eq_one_sub win_meas, h0.1]; rfl)
  have hother := hfirst.trans ((congrArg (fun x ↦ (1 - F μ₀) / v + (1 - F μ₀) * x) hfinal).trans
    (combine_means hle₀ hle hf.ne' hv hv'))
  refine ⟨⟨hf, hlt⟩, hq, strict_layer M measurable_elapsed, ?_, hfinal, hV.2.2.1, hother,
    hother.trans_lt (ENNReal.div_lt_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
      (mul_ne_zero hv hf.ne'))⟩
  rw [hq, ENNReal.mul_div_cancel hv hv', ENNReal.sub_sub_cancel ENNReal.one_ne_top hle, hraw]

end ProbabilityTheory.Restart

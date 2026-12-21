/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.MonteCarloRate
import MathlibExt.Probability.PairwiseIndepSLLN
import MathlibExt.Probability.Statistics.EstimationRisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Estimating an event-time distribution from a single inspection per subject
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
open MathlibExt.Probability.Statistics.EstimationRisk

namespace InformationTheory

private lemma iid_mark_mse {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    (f : α → ℝ) (hf : Measurable f) (h2 : MemLp f 2 ν) (target : ℝ) :
    let P := Measure.pi fun _ : Fin n => ν
    let T := fun x : Fin n → α => (∑ i, f (x i)) / (n : ℝ)
    (∫ x, (T x - target) ^ 2 ∂P) =
      variance f ν / (n : ℝ) + ((∫ z, f z ∂ν) - target) ^ 2 := by
  intro P T
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Y (i : Fin n) (x : Fin n → α) := f (x i)
  have hl : HasLaw f (ν.map f) ν := hasLaw_map hf.aemeasurable
  have hd (i : Fin n) : IdentDistrib (Y i) f P ν :=
    (hl.comp (measurePreserving_eval (fun _ : Fin n => ν) i).hasLaw).identDistrib hl
  have hy (i : Fin n) : MemLp (Y i) 2 P := (hd i).memLp_iff.mpr h2
  have hi : iIndepFun Y P :=
    iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => f)
      (fun _ => hf.aemeasurable)
  have hm : (∫ x, T x ∂P) = ∫ z, f z ∂ν := by
    simpa only [Fintype.card_fin] using
      (MathlibExt.Probability.integral_sample_mean (X := Y)
        (fun i => (hy i).integrable one_le_two) (fun i => (hd i).integral_eq))
  have hv : variance T P = variance f ν / (n : ℝ) := by
    simpa only [Fintype.card_fin] using
      (MathlibExt.Probability.variance_sample_mean (X := Y) hy hi
        (fun i => (hd i).variance_eq))
  have hT : MemLp T 2 P := by
    change MemLp (fun x => (∑ i : Fin n, Y i x) / (n : ℝ)) 2 P
    simp only [div_eq_inv_mul]
    exact (memLp_finsetSum Finset.univ (fun i _ => hy i)).const_mul _
  have h := meanSquaredError_eq_variance_add_sq_expectation_sub
    (μ := ⟨P, inferInstance⟩) (θ := target) hT
  change (∫ x, (T x - target) ^ 2 ∂P) =
    variance T P + ((∫ x, T x ∂P) - target) ^ 2 at h
  simpa only [hm, hv] using h

/-- **A one-sided inspection window estimates the event-time CDF at the midpoint.**

Let the event time have a probability law dominated by twice Lebesgue measure.
Independently inspect it at a uniform time on $[0,1]$, and repeat independently
$n>0$ times. Put $h=1/(2n^{1/3})$. Count the inspections in $(1/2,1/2+h]$
at which the event has already occurred, and divide by $nh$. The resulting
estimator of the event-time CDF at $1/2$ has mean squared error at most $3n^{-2/3}$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.17, p. 668, asks for a two-sided minimax rate under
lower and upper density bounds. The proposed estimator, explicit constant and finite-sample
upper bound using the density ceiling alone are proved here; no lower bound is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem current_status_window_risk {n : ℕ} (hn : 0 < n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdom : μ ≤ (volume : Measure ℝ) + volume) :
    let a : ℝ := 1 / 2
    let b : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
    let h : ℝ := 1 / (2 * b)
    let U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let Q := μ.prod U
    let P := Measure.pi fun _ : Fin n => Q
    let W := Ioc a (a + h)
    let E := {z : ℝ × ℝ | z.2 ∈ W ∧ z.1 ≤ z.2}
    let f := fun z : ℝ × ℝ => h⁻¹ * E.indicator (1 : ℝ × ℝ → ℝ) z
    let T := fun x : Fin n → ℝ × ℝ => (∑ i, f (x i)) / (n : ℝ)
    (∫ x, (T x - μ.real (Iic a)) ^ 2 ∂P) ≤ 3 / b ^ 2 := by
  classical
  intro a b h U Q P W E f T
  let _ : IsProbabilityMeasure U :=
    ⟨by
      change volume.restrict (Icc (0 : ℝ) 1) univ = 1
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let _ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (μ.prod U))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb1 : 1 ≤ b := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hb3 : b ^ 3 = (n : ℝ) := by
    change ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = _
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnR.le]
    norm_num
  have hh : 0 < h := one_div_pos.mpr (mul_pos (by norm_num) hb)
  have hhhalf : h ≤ 1 / 2 := by
    change 1 / (2 * b) ≤ (1 / 2 : ℝ)
    apply (div_le_iff₀ (by positivity : 0 < 2 * b)).2
    linarith
  have hW : MeasurableSet W := measurableSet_Ioc
  have hE : MeasurableSet E :=
    (measurable_snd hW).inter (measurableSet_le measurable_fst measurable_snd)
  have hWu : W ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := hy
    change (1/2:ℝ) < y at hy₁
    change y ≤ 1/2+h at hy₂
    exact ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hy₁.le,
      hy₂.trans (by linarith only [hhhalf] : (1/2:ℝ)+h ≤ 1)⟩
  have hvol : volume W = ENNReal.ofReal h := by
    simp [W, Real.volume_Ioc]
  have hu : U.real W = h := by
    change (volume.restrict (Icc (0 : ℝ) 1)).real W = h
    rw [measureReal_restrict_apply hW, inter_eq_left.mpr hWu]
    change (volume W).toReal = h
    rw [hvol, ENNReal.toReal_ofReal hh.le]
  have hinc : μ.real W ≤ 2 * h := by
    have hm := hdom W
    rw [add_apply, hvol] at hm
    have hc := ENNReal.toReal_mono (by simp) hm
    simpa [measureReal_def, ENNReal.toReal_add, hh.le, two_mul] using hc
  let F := μ.real (Iic a)
  let p := Q.real E
  have rect (v : ℝ) : Q.real (Iic v ×ˢ W) = μ.real (Iic v) * h := by
    change (μ.prod U).real (Iic v ×ˢ W) = _
    rw [measureReal_prod_prod, hu]
  have hlo : F * h ≤ p := by
    have sub : Iic a ×ˢ W ⊆ E := fun _ hz => ⟨hz.2, hz.1.trans hz.2.1.le⟩
    exact (rect a).symm.trans_le (measureReal_mono sub)
  have hhi : p ≤ μ.real (Iic (a + h)) * h := by
    have sub : E ⊆ Iic (a + h) ×ˢ W := fun _ hz => ⟨hz.2.trans hz.1.2, hz.1⟩
    exact (measureReal_mono sub).trans_eq (rect (a + h))
  have ph : p ≤ h := hhi.trans (by
    simpa using mul_le_mul_of_nonneg_right
      (show μ.real (Iic (a + h)) ≤ 1 from measureReal_le_one) hh.le)
  have splitF : μ.real (Iic (a + h)) = F + μ.real W := by
    have hd : Disjoint (Iic a) W :=
      Set.disjoint_left.mpr fun _ hy hw => (not_lt_of_ge hy) hw.1
    calc
      _ = μ.real (Iic a ∪ W) := by
        rw [show Iic a ∪ W = Iic (a + h) from Iic_union_Ioc_eq_Iic (by linarith)]
      _ = _ := measureReal_union hd hW
  have b0 : 0 ≤ p / h - F := sub_nonneg.mpr ((le_div_iff₀ hh).2 hlo)
  have b1 : p / h - F ≤ 2 * h := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hh).2
    refine hhi.trans (mul_le_mul_of_nonneg_right ?_ hh.le)
    rw [splitF]
    linarith
  have bsq : (p / h - F) ^ 2 ≤ (2 * h) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr b1)
      (show 0 ≤ 2 * h + (p / h - F) by linarith)]
  have fm : Measurable f :=
    measurable_const.mul (measurable_const.indicator hE)
  have f2 : MemLp f 2 Q :=
    (ProbabilityTheory.memLp_indicator_one (μ := Q) hE).const_mul _
  have em : (∫ z, f z ∂Q) = p / h := by
    change (∫ z, h⁻¹ * E.indicator (1 : ℝ × ℝ → ℝ) z ∂Q) = p / h
    rw [integral_const_mul, integral_indicator_one hE]
    change h⁻¹ * p = p / h
    ring
  have ev : variance f Q ≤ 1 / h := by
    change variance (fun z => h⁻¹ * E.indicator (1 : ℝ × ℝ → ℝ) z) Q ≤ _
    rw [variance_const_mul]
    calc
      _ ≤ (h⁻¹) ^ 2 * h := mul_le_mul_of_nonneg_left
        ((ProbabilityTheory.variance_indicator_le (μ := Q) hE).trans ph) (sq_nonneg _)
      _ = _ := by field_simp [hh.ne']
  have mse : (∫ x, (T x - F) ^ 2 ∂P) =
      variance f Q / (n : ℝ) + ((∫ z, f z ∂Q) - F) ^ 2 :=
    iid_mark_mse Q hn f fm f2 F
  change (∫ x, (T x - F) ^ 2 ∂P) ≤ _
  rw [mse, em]
  calc
    _ ≤ (1 / h) / (n : ℝ) + (2 * h) ^ 2 :=
      add_le_add (div_le_div_of_nonneg_right ev hnR.le) bsq
    _ = 3 / b ^ 2 := by
      change (1 / (1 / (2 * b))) / (n : ℝ) + (2 * (1 / (2 * b))) ^ 2 = _
      rw [← hb3]
      field_simp [hb.ne']; ring

end InformationTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time traces for the weak Fisher–KPP evolution

Write `i` for the inclusion of the energy space into the space of square-integrable
values. We use the Riesz identification of the energy dual. Regularization by the
inverse of `i.adjoint i + δ I` reduces the time product rule to integration of primitives.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Filter Set Function Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {i : E →L[ℝ] F} {T : ℝ}

private def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private lemma step_zero : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private def Resolves (i : E →L[ℝ] F) (R : ℕ → E →L[ℝ] E) : Prop :=
  ∀ n x z, ⟪i (R n x), i z⟫ + step n * ⟪R n x, z⟫ = ⟪x, z⟫

omit [CompleteSpace F] in
private lemma resolvents (i : E →L[ℝ] F) : ∃ R, Resolves i R := by
  let B : ℕ → E →L[ℝ] E →L[ℝ] ℝ := fun n =>
    (innerSL ℝ).bilinearComp i i + step n • innerSL ℝ
  have he (n : ℕ) (x y : E) : B n x y = ⟪i x, i y⟫ + step n * ⟪x, y⟫ := rfl
  have hc (n) : IsCoercive (B n) := by
    refine ⟨step n, step_pos _, fun x => ?_⟩
    rw [he, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  let L := fun n => (hc n).continuousLinearEquivOfBilin
  refine ⟨fun n => (L n).symm.toContinuousLinearMap, fun n x z => ?_⟩
  change B n ((L n).symm x) z = _
  rw [← (hc n).continuousLinearEquivOfBilin_apply]
  exact congrArg (fun v => ⟪v, z⟫) ((L n).apply_symm_apply x)

variable {R : ℕ → E →L[ℝ] E}

omit [CompleteSpace E] [CompleteSpace F] in
private lemma Resolves.symm (h : Resolves i R) (n : ℕ) (x y : E) :
    ⟪R n x, y⟫ = ⟪x, R n y⟫ := by
  rw [← h n x (R n y), real_inner_comm y, ← h n y (R n x),
    real_inner_comm (i (R n x)), real_inner_comm (R n x)]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma Resolves.coercive (h : Resolves i R) (n : ℕ) (x : E) :
    ‖i (R n x)‖ ^ 2 + step n * ‖R n x‖ ^ 2 = ⟪x, R n x⟫ := by
  simpa only [real_inner_self_eq_norm_sq] using h n x (R n x)

private lemma Resolves.contract (h : Resolves i R) (n : ℕ) (v : E) :
    ‖R n (i.adjoint (i v))‖ ≤ ‖v‖ := by
  let x := R n (i.adjoint (i v))
  have he := h n (i.adjoint (i v)) (x - v)
  rw [adjoint_inner_left, ← sub_eq_zero, ← sub_add_eq_add_sub, ← inner_sub_left,
    ← map_sub, real_inner_self_eq_norm_sq, inner_sub_right, real_inner_self_eq_norm_sq] at he
  have hn : ‖x‖ ^ 2 ≤ ⟪x, v⟫ := by
    by_contra! hn
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (step_pos n)
      (sub_pos.mpr hn))).ne' he
  have hle := hn.trans (real_inner_le_norm x v)
  change ‖x‖ ≤ _
  nlinarith [norm_nonneg v]

private lemma Resolves.strong (h : Resolves i R) (hi : Injective i) (v : E) :
    Tendsto (fun n => R n (i.adjoint (i v))) atTop (𝓝 v) := by
  let A := i.adjoint ∘L i
  have hd : Dense (A.range : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      orthogonal_range]
    have he : A.adjoint = A := by simp [A]
    rw [he, show A = i.adjoint ∘L i by rfl, ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.mpr hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hd.exists_dist_lt v (show 0 < ε / 3 by positivity)
  have he (n : ℕ) : R n (A (A x)) - A x = -(step n) • R n (A x) := by
    apply ext_inner_right ℝ
    intro z
    rw [inner_sub_left, h.symm, real_inner_smul_left, h.symm n (A x), real_inner_comm z (A x)]
    have hh := h n z (A x)
    rw [real_inner_comm (i (A x)), real_inner_comm (A x)] at hh
    rw [show A (A x) = i.adjoint (i (A x)) by rfl, adjoint_inner_left]
    linarith
  have hsm : Tendsto (fun n => step n * ‖x‖) atTop (𝓝 0) := by
    simpa using step_zero.mul_const ‖x‖
  filter_upwards [hsm.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with n hn
  have h₁ : dist (R n (A (A x))) (A x) < ε / 3 := by
    rw [dist_eq_norm, he, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (step_pos _)]
    exact (mul_le_mul_of_nonneg_left (h.contract n x) (step_pos n).le).trans_lt hn
  have h₂ : dist (R n (A v)) (R n (A (A x))) ≤ dist v (A x) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact h.contract n _
  change dist v (A x) < ε / 3 at hx
  change dist (R n (A v)) v < ε
  linarith [dist_triangle (R n (A v)) (R n (A (A x))) (A x), dist_triangle (R n (A v)) (A x) v,
    dist_comm (A x) v]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma Resolves.cauchy_bound (h : Resolves i R) (n m : ℕ) (x : E) :
    ‖i (R n x) - i (R m x)‖ ^ 2 ≤ |⟪x, R n x⟫ - ⟪x, R m x⟫| := by
  have aux (k j : ℕ) (hk : step k ≤ step j) :
      ‖i (R k x) - i (R j x)‖ ^ 2 ≤ ⟪x, R k x⟫ - ⟪x, R j x⟫ := by
    rw [norm_sub_sq_real]
    have hp := mul_nonneg (step_pos k).le (sq_nonneg ‖R k x - R j x‖)
    rw [norm_sub_sq_real] at hp
    nlinarith only [hp, mul_le_mul_of_nonneg_right hk (sq_nonneg ‖R j x‖),
      h.coercive k x, h.coercive j x, h k x (R j x)]
  rcases le_total (step n) (step m) with hnm | hmn
  · exact (aux n m hnm).trans (le_abs_self _)
  · rw [norm_sub_rev, abs_sub_comm]
    exact (aux m n hmn).trans (le_abs_self _)

private lemma Resolves.trace (h : Resolves i R) {x : E} {b : ℝ}
    (he : Tendsto (fun n => ⟪x, R n x⟫) atTop (𝓝 b)) :
    ∃ y : F, Tendsto (fun n => i (R n x)) atTop (𝓝 y) ∧ i.adjoint y = x ∧ ‖y‖ ^ 2 = b := by
  have hc : CauchySeq (fun n => i (R n x)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp he.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hh := hN n hn m hm
    rw [Real.dist_eq] at hh
    rw [dist_eq_norm]
    exact (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq
      ((h.cauchy_bound n m x).trans_lt hh) hε.le)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hz : Tendsto (fun n => step n • R n x) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun n => step n * ⟪x, R n x⟫) atTop (𝓝 0) := by
      simpa using step_zero.mul he
    have hs := ht.sqrt
    rw [Real.sqrt_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => norm_nonneg _) ?_
    intro n
    simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (step_pos _)]
    apply Real.le_sqrt_of_sq_le
    rw [← h.coercive, mul_pow]
    nlinarith only [mul_nonneg (step_pos n).le (sq_nonneg ‖i (R n x)‖)]
  have hxy : i.adjoint y = x := by
    apply ext_inner_right ℝ
    intro z
    rw [adjoint_inner_left]
    have hl := (hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := i z))).add
      (hz.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z)))
    simp only [real_inner_smul_left, h _ _ z, inner_zero_left, add_zero] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  refine ⟨y, hy, hxy, ?_⟩
  have hl := (tendsto_const_nhds (x := y)).inner (𝕜 := ℝ) hy
  have he' : Tendsto (fun n => ⟪y, i (R n x)⟫) atTop (𝓝 b) := by
    apply he.congr'
    exact Eventually.of_forall fun n => by dsimp only; rw [← i.adjoint_inner_left, hxy]
  rw [← real_inner_self_eq_norm_sq]
  exact tendsto_nhds_unique hl he'

/-- The time measure is Lebesgue measure on the open interval `(0,T)`. -/
public abbrev times (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)

/-- The time path `w` has increments given by integration of `g` between any two ordered
times in `[0,T]`. -/
@[expose] public def Primitive (T : ℝ) (w g : ℝ → E) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → w b - w a = ∫ t in Ioc a b, g t

private lemma primitive_square {w g : ℝ → E} (hg : MemLp g 2 (times T))
    (hw : Primitive T w g) (L : E →L[ℝ] E) (hs : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫)
    {b : ℝ} (hb : b ∈ Icc 0 T) :
    ⟪w b, L (w b)⟫ - ⟪w 0, L (w 0)⟫ = 2 * ∫ t in Ioc 0 b, ⟪g t, L (w t)⟫ := by
  let μ := volume.restrict (Ioc 0 b)
  have hμ : μ ≤ times T := by
    rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Measure.restrict_mono (Ioc_subset_Ioc_right hb.2) le_rfl
  have hi : Integrable g μ := (hg.mono_measure hμ).integrable one_le_two
  have hsym (v z : E) : ⟪v, L z⟫ = ⟪z, L v⟫ := (hs _ _).symm.trans (real_inner_comm _ _)
  let F := fun t s => if s ≤ t then ⟪g s, L (g t)⟫ else 0
  have hiF : Integrable (uncurry F) (μ.prod μ) := by
    have H : Integrable (fun p : ℝ × ℝ => ⟪g p.2, L (g p.1)⟫) (μ.prod μ) := by
      have hl := L.integrable_comp hi
      refine (hl.norm.mul_prod hi.norm).mono' ((hi.comp_snd μ).aestronglyMeasurable.inner
        (hl.comp_fst μ).aestronglyMeasurable) ?_
      filter_upwards with p
      exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
    exact H.indicator (measurableSet_le measurable_snd measurable_fst)
  have hl : (fun t => ∫ s, F t s ∂μ) =ᵐ[μ]
      fun t => ⟪w t - w 0, L (g t)⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change (∫ s, (Iic t).indicator (fun s => ⟪g s, L (g t)⟫) s ∂μ) = _
    rw [integral_indicator measurableSet_Iic, show μ.restrict (Iic t) = volume.restrict (Ioc 0 t)
      from by rw [show μ = volume.restrict (Ioc 0 b) from rfl, Measure.restrict_restrict
        measurableSet_Iic, Iic_inter_Ioc_of_le ht.2]]
    rw [hw 0 t le_rfl ht.1.le (ht.2.trans hb.2)]
    simp_rw [real_inner_comm (L (g t))]
    exact integral_inner (hi.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_right ht.2) le_rfl)) _
  have hr : (fun s => ∫ t, F t s ∂μ) =ᵐ[μ]
      fun s => ⟪w b - w s, L (g s)⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    have he : (fun t => F t s) = (Ici s).indicator (fun t => ⟪g t, L (g s)⟫) := by
      funext t
      by_cases h : s ≤ t <;> simp [F, h, hsym (g s) (g t)]
    rw [he, integral_indicator measurableSet_Ici]
    have hm : μ.restrict (Ici s) = volume.restrict (Ioc s b) := by
      unfold μ
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
        Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
        sup_eq_right.mpr hs'.1.le]
    rw [hm, hw s b hs'.1.le hs'.2 hb.2]
    simp_rw [real_inner_comm (L (g s))]
    exact integral_inner (hi.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_left hs'.1.le) le_rfl)) _
  have hiL := hiF.integral_prod_left.congr hl
  have he := (integral_congr_ae hl).symm.trans ((integral_integral_swap hiF).trans
    (integral_congr_ae hr))
  have hc (z : E) : (∫ t, ⟪z, L (g t)⟫ ∂μ) = ⟪z, L (w b - w 0)⟫ := by
    rw [integral_inner (L.integrable_comp hi), L.integral_comp_comm hi, hw 0 b le_rfl hb.1 hb.2]
  have hiw : Integrable (fun t => ⟪w t, L (g t)⟫) μ := by
    have ht := hiL.add ((L.integrable_comp hi).const_inner (𝕜 := ℝ) (w 0))
    simpa only [Pi.add_def, inner_sub_left, sub_add_cancel] using ht
  simp only [inner_sub_left, integral_sub hiw ((L.integrable_comp hi).const_inner (w 0)),
    integral_sub ((L.integrable_comp hi).const_inner (w b)) hiw, hc, map_sub, inner_sub_right] at he
  simp_rw [hsym (g _) (w _)]
  change _ = 2 * ∫ t, ⟪w t, L (g t)⟫ ∂μ
  rw [hsym (w 0) (w b)] at he
  linarith

private lemma energy_limit (h : Resolves i R) (hi : Injective i) {u w g : ℝ → E}
    (hu : MemLp u 2 (times T)) (hg : MemLp g 2 (times T))
    (hw : ∀ᵐ t ∂times T, w t = i.adjoint (i (u t))) {b : ℝ} (hb : b ∈ Icc 0 T) :
    Tendsto (fun n => ∫ t in Ioc 0 b, ⟪g t, R n (w t)⟫) atTop
      (𝓝 (∫ t in Ioc 0 b, ⟪g t, u t⟫)) := by
  have hs : volume.restrict (Ioc 0 b) ≤ times T := by
    rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Measure.restrict_mono (Ioc_subset_Ioc_right hb.2) le_rfl
  have hu' := hu.mono_measure hs
  have hg' := hg.mono_measure hs
  have he : w =ᵐ[volume.restrict (Ioc 0 b)] fun t => i.adjoint (i (u t)) := ae_mono hs hw
  have hm : AEStronglyMeasurable w (volume.restrict (Ioc 0 b)) :=
    (i.adjoint.continuous.comp_aestronglyMeasurable
      (i.continuous.comp_aestronglyMeasurable hu'.aestronglyMeasurable)).congr he.symm
  refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖ * ‖u t‖)
    (fun n => hg'.aestronglyMeasurable.inner ((R n).continuous.comp_aestronglyMeasurable hm))
    (hg'.norm.integrable_mul hu'.norm) ?_ ?_
  · intro n
    filter_upwards [he] with t ht
    rw [ht]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (h.contract n _) (norm_nonneg _))
  · filter_upwards [he] with t ht
    rw [ht]
    exact tendsto_const_nhds.inner (h.strong hi _)

private lemma continuous_trace {w g : ℝ → E} (hg : MemLp g 2 (times T))
    (hw : Primitive T w g) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 T)) {y : ℝ → F}
    (he : ∀ t ∈ Icc 0 T, i.adjoint (y t) = w t ∧ ‖y t‖ ^ 2 = b t ∧ y t ∈ closure (range i)) :
    ContinuousOn y (Icc 0 T) := by
  have hg' : IntegrableOn g (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact hg.integrable one_le_two
  have hc : ContinuousOn w (Icc 0 T) := by
    have hc : ContinuousOn (fun t => w 0 + ∫ s in Ioc 0 t, g s) (Icc 0 T) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive hg')
    refine hc.congr ?_
    intro t ht
    exact (sub_eq_iff_eq_add'.mp (hw 0 t le_rfl ht.1 ht.2))
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (he t ht).2.2 _ (half_pos hε)
  let P := fun s => b s - 2 * ⟪w s, v⟫ + ‖i v‖ ^ 2
  have hP : ContinuousOn P (Icc 0 T) :=
    (hb.sub (continuousOn_const.mul (hc.inner continuousOn_const))).add continuousOn_const
  have heq (s) (hs : s ∈ Icc 0 T) : P s = dist (y s) (i v) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, ← adjoint_inner_left, (he s hs).1, (he s hs).2.1]
  have hlt : P t < (ε / 2) ^ 2 := by
    rw [heq _ ht]
    exact pow_lt_pow_left₀ hv dist_nonneg (by norm_num)
  filter_upwards [(hP t ht).eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with s hs hs'
  rw [heq s hs'] at hs
  have hh := (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq hs (half_pos hε).le)
  exact (dist_triangle_right _ _ _).trans_lt (by linarith)

/-- For an injective continuous linear map between real Hilbert spaces and `T > 0`, if
`u,g` are square-integrable in the first space and `i.adjoint i u` agrees almost everywhere
with a primitive `w` of `g`, then `i u` has a continuous representative on `[0,T]`.
Its adjoint image agrees with `w` everywhere there and its squared norm changes from
time zero by twice the integral of the dual pairing. -/
public theorem energy_trace (hi : Injective i) (hT : 0 < T) {u w g : ℝ → E}
    (hu : MemLp u 2 (times T)) (hg : MemLp g 2 (times T))
    (hw : Primitive T w g) (he : ∀ᵐ t ∂times T, w t = i.adjoint (i (u t))) :
    ∃ y : ℝ → F, ContinuousOn y (Icc 0 T) ∧ (∀ᵐ t ∂times T, y t = i (u t)) ∧
      ∀ t ∈ Icc 0 T, i.adjoint (y t) = w t ∧ ‖y t‖ ^ 2 - ‖y 0‖ ^ 2 =
        2 * ∫ s in Ioc 0 t, ⟪g s, u s⟫ := by
  classical
  obtain ⟨R, hR⟩ := resolvents i
  let e := fun t => 2 * ∫ s in Ioc 0 t, ⟪g s, u s⟫
  let p := fun n t => ⟪w t, R n (w t)⟫
  have hlim (t) (ht : t ∈ Icc 0 T) :
      Tendsto (fun n => p n t - p n 0) atTop (𝓝 (e t)) := by
    simp only [p, primitive_square hg hw _ (hR.symm _) ht]
    exact (energy_limit hR hi hu hg he ht).const_mul 2
  have : NeZero (times T) := ⟨by
    intro h
    have h' := congrArg (fun μ : Measure ℝ => μ univ) h
    simp [times, hT.not_ge] at h'⟩
  obtain ⟨a, ha, hae⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo
    (a := (0 : ℝ)) (b := T))).and he).exists
  have hp : Tendsto (fun n => p n a) atTop (𝓝 ⟪w a, u a⟫) :=
    tendsto_const_nhds.inner (𝕜 := ℝ) (show Tendsto (fun n => R n (w a)) atTop (𝓝 (u a)) by
      rw [hae]; exact hR.strong hi _)
  have h0 := hp.sub (hlim a (Ioo_subset_Icc_self ha))
  simp only [sub_sub_cancel] at h0
  let b := fun t => e t + (⟪w a, u a⟫ - e a)
  have htrace (t) (ht : t ∈ Icc 0 T) : ∃ y, Tendsto (fun n => i (R n (w t))) atTop (𝓝 y) ∧
      i.adjoint y = w t ∧ ‖y‖ ^ 2 = b t := by
    apply hR.trace
    simpa only [p, sub_add_cancel] using (hlim t ht).add h0
  choose Y hY using htrace
  let y := fun t => if ht : t ∈ Icc 0 T then Y t ht else 0
  have h (t) (ht : t ∈ Icc 0 T) : Tendsto (fun n => i (R n (w t))) atTop (𝓝 (y t)) ∧
      i.adjoint (y t) = w t ∧ ‖y t‖ ^ 2 = b t := by simpa only [y, ht, ↓reduceDIte] using hY t ht
  have hint : Integrable (fun s => ⟪g s, u s⟫) (times T) := by
    refine (hg.norm.integrable_mul hu.norm).mono'
      (hg.aestronglyMeasurable.inner hu.aestronglyMeasurable) ?_
    filter_upwards with t using norm_inner_le_norm _ _
  have hc : ContinuousOn b (Icc 0 T) := by
    have hcc : IntegrableOn (fun s => ⟪g s, u s⟫) (Icc 0 T) := by
      rwa [integrableOn_Icc_iff_integrableOn_Ioo]
    exact (continuousOn_const.mul (intervalIntegral.continuousOn_primitive hcc)).add
      continuousOn_const
  refine ⟨y, continuous_trace hg hw hc (i := i) ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨(h t ht).2.1, (h t ht).2.2, mem_closure_of_tendsto (h t ht).1
      (Eventually.of_forall fun n => ⟨_, rfl⟩)⟩
  · filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have ht' := (h t (Ioo_subset_Icc_self hmem)).1
    rw [ht] at ht'
    exact tendsto_nhds_unique ht' ((i.continuous.tendsto _).comp (hR.strong hi _))
  · intro t ht
    refine ⟨(h t ht).2.1, ?_⟩
    rw [(h t ht).2.2, (h 0 ⟨le_rfl, hT.le⟩).2.2]
    simp [b, e]

/-! ### A convex chain rule

Integrate a supporting-plane inequality between `t` and `t + r` over an interior interval.
Both sides are differentiable in the shift at zero, where equality holds. Translation in
`L²` makes the derivative of the integrated dual pairing continuous.
-/

omit [CompleteSpace E] in
private lemma correlation {a b : ℝ} {g v : ℝ → E} (hg : MemLp g 2 volume)
    (hv : MemLp v 2 (volume.restrict (Ioc a b))) :
    Continuous fun r => ∫ t in Ioc a b, ⟪v t, g (r + t)⟫ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let V := (Ioc a b).indicator v
  have hm : MemLp V 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hv
  have hc : Continuous (fun r : ℝ => DomAddAct.mk r +ᵥ hg.toLp g) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have he (r : ℝ) : (∫ t in Ioc a b, ⟪v t, g (r + t)⟫) =
      ⟪hm.toLp V, DomAddAct.mk r +ᵥ hg.toLp g⟫ := by
    rw [← integral_indicator measurableSet_Ioc, L2.inner_def, DomAddAct.mk_vadd_toLp]
    apply integral_congr_ae
    have ht : MemLp (fun t => g (r + t)) 2 volume :=
      hg.comp_measurePreserving (measurePreserving_add_left volume r)
    filter_upwards [hm.coeFn_toLp, ht.coeFn_toLp] with t hv' hg'
    change _ = ⟪hm.toLp V t, ht.toLp _ t⟫
    rw [hv', hg']
    by_cases h : t ∈ Ioc a b <;> simp [V, h]
  simp_rw [he]
  exact continuous_const.inner hc

omit [CompleteSpace E] in
private lemma shift_integrable {a b h : ℝ} {g v : ℝ → E} (hg : MemLp g 2 volume)
    (hm : StronglyMeasurable g) (hv : MemLp v 2 (volume.restrict (Ioc a b))) :
    Integrable (fun p : ℝ × ℝ => ⟪v p.2, g (p.1 + p.2)⟫)
      ((volume.restrict (uIoc 0 h)).prod (volume.restrict (Ioc a b))) := by
  let μ := volume.restrict (uIoc 0 h)
  have : IsFiniteMeasure μ := by unfold μ Set.uIoc; infer_instance
  let ν := volume.restrict (Ioc a b)
  have hg' : Integrable (fun t => ‖g t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hgm : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.1 + p.2)) (μ.prod ν) :=
    (hm.comp_measurable (measurable_fst.add measurable_snd)).aestronglyMeasurable
  have hgg : MemLp (fun p : ℝ × ℝ => g (p.1 + p.2)) 2 (μ.prod ν) := by
    have hh : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖g (p.1 + p.2)‖ ^ 2) (μ.prod ν) :=
      (continuous_pow 2).comp_aestronglyMeasurable hgm.norm
    rw [memLp_two_iff_integrable_sq_norm hgm, integrable_prod_iff hh]
    have hi (r : ℝ) : Integrable (fun t => ‖g (r + t)‖ ^ 2) volume :=
      (measurePreserving_add_left volume r).integrable_comp_of_integrable hg'
    refine ⟨Eventually.of_forall fun r => (hi r).integrableOn, ?_⟩
    refine (integrable_const (∫ t, ‖g t‖ ^ 2)).mono'
      hh.norm.integral_prod_right' ?_
    filter_upwards with r
    change ‖∫ t in Ioc a b, ‖‖g (r + t)‖ ^ 2‖‖ ≤ ∫ t, ‖g t‖ ^ 2
    have hsq (y : ℝ) : ‖y ^ 2‖ = y ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [hsq]
    rw [Real.norm_of_nonneg (integral_nonneg (fun t => sq_nonneg ‖g (r + t)‖))]
    exact (setIntegral_le_integral (hi r) (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq
      (integral_add_left_eq_self (fun t => ‖g t‖ ^ 2) r)
  have hv' : MemLp (fun p : ℝ × ℝ => v p.2) 2 (μ.prod ν) := hv.comp_snd μ
  refine (hv'.norm.integrable_mul hgg.norm).mono'
    (hv'.aestronglyMeasurable.inner hgg.aestronglyMeasurable) ?_
  filter_upwards with p using norm_inner_le_norm _ _

private lemma shifted_increment {g w : ℝ → E} (hg : MemLp g 2 volume) (hw : Primitive T w g)
    {t h : ℝ} (ht : t ∈ Icc 0 T) (hh : t + h ∈ Icc 0 T) (x : E) :
    (∫ r in (0 : ℝ)..h, ⟪x, g (r + t)⟫) = ⟪x, w (t + h) - w t⟫ := by
  have hi {a b : ℝ} : IntegrableOn g (Ioc a b) := (hg.restrict _).integrable one_le_two
  rw [intervalIntegral.integral_comp_add_right (fun s => ⟪x, g s⟫), zero_add, add_comm h t]
  rcases le_total t (t + h) with hle | hle
  · rw [intervalIntegral.integral_of_le hle, hw t _ ht.1 hle hh.2]
    exact integral_inner hi x
  · rw [intervalIntegral.integral_of_ge hle, ← neg_sub, hw _ t hh.1 hle ht.2, inner_neg_right]
    exact congrArg Neg.neg (integral_inner hi x)

private lemma derivative_shift {w g v : ℝ → E} (hg : MemLp g 2 (times T))
    (hw : Primitive T w g) (hv : MemLp v 2 (times T)) {a b : ℝ} (ha : 0 < a)
    (hb : b < T) : HasDerivAt (fun h => ∫ t in Ioc a b, ⟪v t, w (t + h) - w t⟫)
      (∫ t in Ioc a b, ⟪v t, g t⟫) 0 := by
  let u := (Ioo 0 T).indicator g
  have hm : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hg
  let G := hm.toLp u
  have he : G =ᵐ[times T] g := by
    filter_upwards [ae_restrict_of_ae hm.coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
      with t ht ht'
    exact ht.trans (indicator_of_mem ht' g)
  have hμ : volume.restrict (Ioc a b) ≤ times T :=
    Measure.restrict_mono (show Ioc a b ⊆ Ioo 0 T from fun _ hx =>
      ⟨ha.trans hx.1, hx.2.trans_lt hb⟩) le_rfl
  have hv' := hv.mono_measure hμ
  have hW : Primitive T w G := by
    intro s t hs hst ht
    rw [hw s t hs hst ht]
    refine integral_congr_ae (ae_mono ?_ he.symm)
    rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl
  let K := fun r => ∫ t in Ioc a b, ⟪v t, G (r + t)⟫
  have hc : Continuous K := correlation (Lp.memLp G) hv'
  have hK : (∫ t in Ioc a b, ⟪v t, g t⟫) = K 0 := by
    unfold K
    apply integral_congr_ae
    filter_upwards [ae_mono hμ he] with t ht
    simp [ht]
  rw [hK]
  refine (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr ha), gt_mem_nhds (sub_pos.mpr hb)]
    with h h₁ h₂
  have hi := shift_integrable (h := h) (Lp.memLp G) (Lp.stronglyMeasurable G) hv'
  dsimp only [K]
  rw [intervalIntegral_integral_swap (f := fun r t => ⟪v t, G (r + t)⟫) hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (shifted_increment (Lp.memLp G) hW
    (show t ∈ Icc 0 T from ⟨(ha.trans ht.1).le, ht.2.trans hb.le⟩)
    (show t + h ∈ Icc 0 T by constructor <;> linarith [ht.1, ht.2]) (v t)).symm

private lemma derivative_integral_shift {J : ℝ → ℝ} (hc : ContinuousOn J (Icc 0 T))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    HasDerivAt (fun h => ∫ t in Ioc a b, J (t + h) - J t) (J b - J a) 0 := by
  have H (x : ℝ) (hx : x ∈ Ioo 0 T) :
      HasDerivAt (fun h => ∫ t in (0 : ℝ)..h, J (x + t)) (J x) 0 := by
    let U := Ioo (-x) (T - x)
    have ho : U ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hx.1) (sub_pos.mpr hx.2)
    have hm : ContinuousOn (fun t => J (x + t)) U := by
      refine hc.comp (continuous_const.add continuous_id).continuousOn ?_
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    simpa using intervalIntegral.integral_hasDerivAt_right
      (IntervalIntegrable.refl (f := fun t => J (x + t)) (a := (0 : ℝ)) (μ := volume))
      (hm.stronglyMeasurableAtFilter isOpen_Ioo 0 (mem_of_mem_nhds ho)) (hm.continuousAt ho)
  refine ((H b ⟨ha.trans_le hab, hb⟩).sub (H a ⟨ha, hab.trans_lt hb⟩)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr ha), gt_mem_nhds (sub_pos.mpr hb)]
    with h h₁ h₂
  have hi {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) : IntervalIntegrable J volume x y :=
    (hc.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hax : a ∈ Icc 0 T := ⟨ha.le, hab.trans hb.le⟩
  have hbx : b ∈ Icc 0 T := ⟨ha.le.trans hab, hb.le⟩
  have hat : a + h ∈ Icc 0 T := by constructor <;> linarith
  have hbt : b + h ∈ Icc 0 T := by constructor <;> linarith
  have htr : IntervalIntegrable (fun t => J (t + h)) volume a b := by
    simpa using (hi hat hbt).comp_add_right h
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_sub htr (hi hax hbx),
    intervalIntegral.integral_comp_add_right J, Pi.sub_apply,
    intervalIntegral.integral_comp_add_left J, intervalIntegral.integral_comp_add_left J,
    add_zero, add_zero]
  exact intervalIntegral.integral_interval_sub_interval_comm' (hi hat hbt) (hi hax hbx) (hi hat hax)

private lemma interior_chain {w g v : ℝ → E} {J : ℝ → ℝ} (hg : MemLp g 2 (times T))
    (hw : Primitive T w g) (hv : MemLp v 2 (times T)) (hc : ContinuousOn J (Icc 0 T))
    (hs : ∀ᵐ t ∂times T, ∀ r ∈ Icc 0 T, ⟪v t, w r - w t⟫ ≤ J r - J t)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    J b - J a = ∫ t in Ioc a b, ⟪v t, g t⟫ := by
  let F := fun h => ∫ t in Ioc a b, J (t + h) - J t
  let G := fun h => ∫ t in Ioc a b, ⟪v t, w (t + h) - w t⟫
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.le hb.le
  have hμ : volume.restrict (Ioc a b) ≤ times T :=
    Measure.restrict_mono (show Ioc a b ⊆ Ioo 0 T from fun _ hx =>
      ⟨ha.trans hx.1, hx.2.trans_lt hb⟩) le_rfl
  have hi : IntegrableOn g (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact hg.integrable one_le_two
  have hcw : ContinuousOn w (Icc 0 T) := by
    have h' : ContinuousOn (fun t => w 0 + ∫ s in Ioc 0 t, g s) (Icc 0 T) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive hi)
    exact h'.congr fun t ht => sub_eq_iff_eq_add'.mp (hw 0 t le_rfl ht.1 ht.2)
  have hmin : IsLocalMin (fun h => F h - G h) 0 := by
    have h₁ : ∀ᶠ h in 𝓝 (0 : ℝ), -a < h ∧ h < T - b :=
      (lt_mem_nhds (neg_lt_zero.mpr ha)).and (gt_mem_nhds (sub_pos.mpr hb))
    filter_upwards [h₁] with h hh
    have hm : MapsTo (fun t => t + h) (Icc a b) (Icc 0 T) := by
      intro t ht; constructor <;> linarith [ht.1, ht.2, hh.1, hh.2]
    have htr : ContinuousOn (fun t => t + h) (Icc a b) :=
      (continuous_id.add continuous_const).continuousOn
    have hW := (hcw.comp htr hm).sub (hcw.mono hsub)
    have hJ := (hc.comp htr hm).sub (hc.mono hsub)
    have hI : IntegrableOn (fun t => J (t + h) - J t) (Ioc a b) :=
      (hJ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
    have hV := (hv.mono_measure hμ).integrable one_le_two
    have hL : IntegrableOn (fun t => ⟪v t, w (t + h) - w t⟫) (Ioc a b) := by
      refine (hV.norm.mul_const C).mono' (hV.aestronglyMeasurable.inner
        ((hW.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hC t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
    have h0 : F 0 - G 0 = 0 := by simp [F, G]
    change F 0 - G 0 ≤ F h - G h
    rw [h0, sub_nonneg]
    refine integral_mono_ae hL hI ?_
    filter_upwards [ae_mono hμ hs, ae_restrict_mem measurableSet_Ioc] with t ht ht'
    exact ht _ (hm (Ioc_subset_Icc_self ht'))
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero
    ((derivative_integral_shift hc ha hab hb).sub (derivative_shift hg hw hv ha hb)))

/-- For `T > 0`, suppose a continuous scalar energy `J` on `[0,T]` has a supporting
vector `v t` at almost every time along the Hilbert-space primitive `w` of `g`.
If `v` and `g` are square-integrable, the energy increments on `[0,T]` are the
integrals of `⟪v,g⟫`. -/
public theorem convex_chain {w g v : ℝ → E} {J : ℝ → ℝ} (hT : 0 < T)
    (hg : MemLp g 2 (times T)) (hw : Primitive T w g) (hv : MemLp v 2 (times T))
    (hc : ContinuousOn J (Icc 0 T))
    (hs : ∀ᵐ t ∂times T, ∀ r ∈ Icc 0 T, ⟪v t, w r - w t⟫ ≤ J r - J t) :
    Primitive T J (fun t => ⟪v t, g t⟫) := by
  let f := fun t => ⟪v t, g t⟫
  have hi : IntegrableOn f (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    refine (hv.norm.integrable_mul hg.norm).mono'
      (hv.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
    filter_upwards with t using norm_inner_le_norm _ _
  let P := fun t => ∫ s in Ioc 0 t, f s
  have hP : ContinuousOn P (Icc 0 T) := intervalIntegral.continuousOn_primitive hi
  have hp {s t : ℝ} (h : 0 ≤ s) (hle : s ≤ t) (ht : t ≤ T) :
      P t - P s = ∫ r in Ioc s t, f r := by
    have H {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : IntervalIntegrable f volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hi.mono_set (Icc_subset_Icc ha hb))
    unfold P
    rw [← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_of_le hle,
      ← intervalIntegral.integral_of_le (h.trans hle)]
    exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
      (H le_rfl h (hle.trans ht)) (H h hle ht)).symm
  let D := fun t => J t - P t
  have hD : ContinuousOn D (Icc 0 T) := hc.sub hP
  have he (s t : ℝ) (hs' : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) (hle : s ≤ t) : D t = D s := by
    dsimp [D]
    have h := interior_chain hg hw hv hc hs hs'.1 hle ht.2
    linarith only [h.trans (hp hs'.1.le hle ht.2.le).symm]
  let a := T / 2
  have ha : a ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have heq : EqOn D (fun _ => D a) (Icc 0 T) := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.mp
      (show t ∈ closure (Ioo 0 T) by rwa [closure_Ioo hT.ne])
    have hlim := (hD t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxt, Eventually.of_forall fun n => Ioo_subset_Icc_self (hx n)⟩)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    rcases le_total a (x n) with hl | hl
    · exact (he _ _ ha (hx n) hl).symm
    · exact he _ _ (hx n) ha hl
  intro s t hs' hst ht
  have hh : J t - P t = J s - P s := (heq (show t ∈ Icc 0 T from ⟨hs'.trans hst, ht⟩)).trans
    (heq (show s ∈ Icc 0 T from ⟨hs', hst.trans ht⟩)).symm
  exact (show J t - J s = P t - P s by linarith).trans (hp hs' hst ht)

/-! ### Recovering a primitive from time tests -/

open scoped ContDiff

/-- Integration of a Hilbert-space pairing over a time triangle in either order, for
integrable functions on the open interval `(0,T)`. -/
public theorem triangle_integral {g z : ℝ → E} (hg : Integrable g (times T))
    (hz : Integrable z (times T)) :
    (∫ t in Ioo 0 T, ⟪∫ s in Ioc 0 t, g s, z t⟫) =
      ∫ s in Ioo 0 T, ⟪g s, ∫ t in Ioc s T, z t⟫ := by
  let μ := volume.restrict (Ioc 0 T)
  have hμ : times T = μ := Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hμ] at hg hz
  let K := fun t s => if s ≤ t then ⟪g s, z t⟫ else 0
  have hi : Integrable (uncurry K) (μ.prod μ) := by
    have H : Integrable (fun p : ℝ × ℝ => ⟪g p.2, z p.1⟫) (μ.prod μ) := by
      refine (hz.norm.mul_prod hg.norm).mono' ((hg.comp_snd μ).aestronglyMeasurable.inner
        (hz.comp_fst μ).aestronglyMeasurable) ?_
      filter_upwards with p
      exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
    exact H.indicator (measurableSet_le measurable_snd measurable_fst)
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
  refine (integral_congr_ae ?_).trans ((integral_integral_swap hi).trans (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change _ = ∫ s, (Iic t).indicator (fun s => ⟪g s, z t⟫) s ∂μ
    rw [integral_indicator measurableSet_Iic, show μ.restrict (Iic t) = volume.restrict (Ioc 0 t)
      from by unfold μ; rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le ht.2]]
    simp_rw [real_inner_comm (z t)]
    exact (integral_inner (hg.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_right ht.2) le_rfl)) _).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change (∫ t, (Ici s).indicator (fun t => ⟪g s, z t⟫) t ∂μ) = _
    rw [integral_indicator measurableSet_Ici, show μ.restrict (Ici s) = volume.restrict (Ioc s T)
      from by
        unfold μ
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
          Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
          sup_eq_right.mpr hs.1.le]]
    exact integral_inner (hz.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_left hs.1.le) le_rfl)) _

omit [CompleteSpace E] in
/-- Integrating from zero gives a primitive, continuous on the closed time interval,
for any integrable Hilbert-space function on `(0,T)`. -/
public theorem primitive_integral {g : ℝ → E} (hg : Integrable g (times T)) :
    Primitive T (fun t => ∫ s in Ioc 0 t, g s) g ∧
      ContinuousOn (fun t => ∫ s in Ioc 0 t, g s) (Icc 0 T) := by
  have hi : IntegrableOn g (Icc 0 T) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  refine ⟨?_, intervalIntegral.continuousOn_primitive hi⟩
  intro a b ha hab hb
  have H {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) : IntervalIntegrable g volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr (hi.mono_set (Icc_subset_Icc hx hy))
  dsimp only
  rw [← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le (ha.trans hab)]
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (H le_rfl ha (hab.trans hb)) (H ha hab hb)).symm

/-- A smooth real time test compactly supported in `(0,T)`. -/
public abbrev TimeTest (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.IsTimeTest T φ

private lemma zero_mean_primitive {f : ℝ → ℝ} (hf : TimeTest T f)
    (he : ∫ t in Ioo 0 T, f t = 0) : ∃ φ, TimeTest T φ ∧ deriv φ = f := by
  let φ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hd (t) : HasDerivAt φ (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.1.continuous.intervalIntegrable 0 t)
      (hf.1.continuous.stronglyMeasurableAtFilter _ _) hf.1.continuous.continuousAt
  have hd' : deriv φ = f := funext fun t => (hd t).deriv
  have hdf : Differentiable ℝ φ := fun t => (hd t).differentiableAt
  have hz (t) (ht : t ∉ Ioo 0 T) : φ t = 0 := by
    unfold φ
    rcases le_or_gt t 0 with h | h
    · rw [intervalIntegral.integral_of_ge h]
      have H : (∫ s in Ioc t 0, f s) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        exact image_eq_zero_of_notMem_tsupport (fun hy => (hf.2.2 hy).1.not_ge hs.2)
      simp [H]
    have hT : T ≤ t := le_of_not_gt fun h' => ht ⟨h, h'⟩
    rw [intervalIntegral.integral_eq_integral_of_support_subset
      ((subset_tsupport f).trans (hf.2.2.trans (fun _ hx => ⟨hx.1, hx.2.le.trans hT⟩)))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)
      (f := f) (μ := volume) (fun x hx => image_eq_zero_of_notMem_tsupport
        (fun hy => hx (hf.2.2 hy)))).symm.trans he
  have hs : tsupport φ ⊆ Ioo 0 T := by
    intro t ht
    by_contra hn
    have hnt : t ∉ tsupport f := fun h => hn (hf.2.2 h)
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport f).isOpen_compl.mem_nhds hnt)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
    filter_upwards [ball_mem_nhds t hr] with y hy
    have hder : EqOn (deriv φ) 0 (ball t r) := by
      rw [hd']
      exact fun x hx => image_eq_zero_of_notMem_tsupport (h hx)
    exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected
      hdf.differentiableOn hder hy (mem_ball_self hr)).trans (hz t hn)
  refine ⟨φ, ⟨contDiff_infty_iff_deriv.mpr ⟨hdf, hd' ▸ hf.1⟩, ?_, hs⟩, hd'⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self)

private lemma constant_of_tests (hT : 0 < T) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T))
    (he : ∀ φ, TimeTest T φ → ∫ t in Ioo 0 T, deriv φ t * u t = 0) :
    ∀ t ∈ Icc 0 T, u t = u 0 := by
  let b : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  let η := b.normed volume
  have hη : TimeTest T η := by
    refine ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩
    unfold η
    rw [b.tsupport_normed_eq]
    intro x hx
    have hx' : |x - T / 2| ≤ T / 4 := by simpa [b, Real.dist_eq] using mem_closedBall.mp hx
    constructor <;> linarith [abs_le.mp hx']
  have h1 : ∫ t in Ioo 0 T, η t = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hη.2.2 h)))]
    exact b.integral_normed
  let c := ∫ t in Ioo 0 T, η t * u t
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn (fun t => f t * u t) (Ioo 0 T) :=
    ((hf.continuousOn.mul hu).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have htest (f : ℝ → ℝ) (hf : TimeTest T f) :
      (∫ t in Ioo 0 T, f t * u t) = (∫ t in Ioo 0 T, f t) * c := by
    let m := ∫ t in Ioo 0 T, f t
    let g := fun t => f t - m * η t
    have hg : TimeTest T g := by
      refine ⟨hf.1.sub (contDiff_const.mul hη.1), hf.2.1.sub hη.2.1.mul_left, ?_⟩
      refine (tsupport_sub _ _).trans (union_subset hf.2.2 ?_)
      exact tsupport_mul_subset_right.trans hη.2.2
    have hμ : ∫ t in Ioo 0 T, g t = 0 := by
      unfold g
      rw [integral_sub (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).integrableOn
        ((hη.1.continuous.integrable_of_hasCompactSupport hη.2.1).integrableOn.const_mul _),
        integral_const_mul, h1, mul_one]
      exact sub_self m
    obtain ⟨φ, hφ, hd⟩ := zero_mean_primitive hg hμ
    have h := he φ hφ
    rw [hd] at h
    unfold g at h
    simp_rw [sub_mul, mul_assoc] at h
    rw [integral_sub (hi hf.1.continuous) ((hi hη.1.continuous).const_mul _),
      integral_const_mul] at h
    exact sub_eq_zero.mp h
  have ha : u =ᵐ[volume.restrict (Icc 0 T)] fun _ => c := by
    have hl : LocallyIntegrableOn (fun t => u t - c) (Ioo 0 T) volume :=
      ((hu.sub continuousOn_const).mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have heq : (fun t => u t - c) =ᵐ[times T] 0 := by
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl ?_
      intro f hd hc hs
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)]
      · simp_rw [smul_eq_mul, mul_sub]
        rw [integral_sub (hi hd.continuous)
          ((hd.continuous.integrable_of_hasCompactSupport hc).integrableOn.mul_const _),
          integral_mul_const, htest f ⟨hd, hc, hs⟩, sub_self]
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport (f := f) (fun h => hx (hs h)), zero_smul]
    exact heq.mono fun t ht => sub_eq_zero.mp ht
  have heq := Measure.eqOn_Icc_of_ae_eq volume hT.ne ha hu continuousOn_const
  exact fun t ht => (heq ht).trans (heq (left_mem_Icc.mpr hT.le)).symm

private lemma integrated_test {g : ℝ → E} (hg : Integrable g (times T))
    {φ : ℝ → ℝ} (hφ : TimeTest T φ) (x : E) :
    (∫ t in Ioo 0 T, deriv φ t * ⟪∫ s in Ioc 0 t, g s, x⟫) =
      -(∫ t in Ioo 0 T, φ t * ⟪g t, x⟫) := by
  let z := fun t => deriv φ t • x
  have hc := hφ.1.continuous_deriv (by simp)
  have hz : Integrable z (times T) :=
    ((hc.smul continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have he (t) (ht : t ∈ Ioo 0 T) : ∫ s in Ioc t T, z s = (-φ t) • x := by
    unfold z
    rw [integral_smul_const, ← intervalIntegral.integral_of_le ht.2.le,
      intervalIntegral.integral_deriv_eq_sub (fun s _ => hφ.1.differentiable (by simp) s)
        (hc.intervalIntegrable _ _), image_eq_zero_of_notMem_tsupport (f := φ)
        (fun h => lt_irrefl _ (hφ.2.2 h).2), zero_sub]
  have H := triangle_integral hg hz
  unfold z at H
  simp only [real_inner_smul_right] at H
  rw [H, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change ⟪g t, ∫ s in Ioc t T, z s⟫ = _
  rw [he t ht, real_inner_smul_right, neg_mul]

/-- A continuous Hilbert-space path on `[0,T]`, with `T > 0`, whose scalar pairings
have a given integrable distributional derivative is a primitive of that derivative. -/
public theorem primitive_of_tests {w g : ℝ → E} (hT : 0 < T)
    (hw : ContinuousOn w (Icc 0 T)) (hg : Integrable g (times T))
    (h : ∀ (x : E) (φ : ℝ → ℝ), TimeTest T φ →
      (∫ t in Ioo 0 T, deriv φ t * ⟪w t, x⟫) = -(∫ t in Ioo 0 T, φ t * ⟪g t, x⟫)) :
    Primitive T w g := by
  obtain ⟨hp, hc⟩ := primitive_integral hg
  let P := fun t => ∫ s in Ioc 0 t, g s
  intro a b ha hab hb
  apply ext_inner_right ℝ
  intro x
  have he (t) (ht : t ∈ Icc 0 T) : ⟪w t - P t, x⟫ = ⟪w 0 - P 0, x⟫ := by
    have hm : ContinuousOn (fun t => ⟪w t - P t, x⟫) (Icc 0 T) :=
      (hw.sub hc).inner continuousOn_const
    refine constant_of_tests hT hm ?_ t ht
    intro φ hφ
    have hd := hφ.1.continuous_deriv (by simp)
    have hi (u : ℝ → E) (hu : ContinuousOn u (Icc 0 T)) :
        IntegrableOn (fun t => deriv φ t * ⟪u t, x⟫) (Ioo 0 T) := by
      exact ((hd.continuousOn.mul (hu.inner continuousOn_const)).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    simp_rw [inner_sub_left, mul_sub]
    rw [integral_sub (hi _ hw) (hi _ hc), h x φ hφ, integrated_test hg hφ, sub_self]
  have h₁ := he a ⟨ha, hab.trans hb⟩
  have h₂ := he b ⟨ha.trans hab, hb⟩
  have h₃ : P b - P a = ∫ s in Ioc a b, g s := hp a b ha hab hb
  rw [← h₃, inner_sub_left, inner_sub_left]
  simp only [inner_sub_left] at h₁ h₂
  linarith

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

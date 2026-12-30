/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Fisher–KPP reaction on energy paths

Interpolate between the spatial `L²` and `L⁵` norms to put each factor in `L⁶` in time
with values in `L^(5 / 2)`. The product pairs with a spatial `L⁵` test and belongs to `L³`
in time, gaining one sixth of a power of the time horizon on passing to `L²`.
We identify the dual of the energy space with the space itself by Riesz representation
and take the fixed point in the closed unit ball of the forcing space.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Function Set Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {α V : Type*} [MeasurableSpace α] {μ : Measure α} {ν : Measure ℝ}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Both the time `L²` norm in `V` and almost every spatial `L²` norm via `i` are at most `U`. -/
@[expose] public def EnergyBound (i : V →L[ℝ] Lp ℝ 2 μ) (u : Lp V 2 ν) (U : ℝ) : Prop :=
  ‖u‖ ≤ U ∧ ∀ᵐ t ∂ν, ‖i (u t)‖ ≤ U

/-- The spatial exponent five is at least one. -/
public scoped instance factFive : Fact (1 ≤ (5 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance factFiveHalves : Fact (1 ≤ (5 : ℝ≥0∞) / 2) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]; norm_num⟩

local instance factFiveQuarters : Fact (1 ≤ (5 : ℝ≥0∞) / 4) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]; norm_num⟩

variable {i : V →L[ℝ] Lp ℝ 2 μ} {s : V →L[ℝ] Lp ℝ 5 μ} {A U : ℝ}

private lemma norm_mul {p q r : ℝ≥0∞} [p.HolderTriple q r] {f g : α → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    lpNorm (f * g) r μ ≤ lpNorm f p μ * lpNorm g q μ := by
  unfold lpNorm
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne hg.ne)
    (eLpNorm_smul_le_mul_eLpNorm (r := r) (p := p) (q := q) hf.aestronglyMeasurable
      hg.aestronglyMeasurable)

omit [InnerProductSpace ℝ V] in
private lemma norm_power {p q : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (hp : p * ENNReal.ofReal r = q)
    {f : α → V} (h : MemLp f q μ) :
    MemLp (fun x => ‖f x‖ ^ r) p μ ∧ lpNorm (fun x => ‖f x‖ ^ r) p μ = lpNorm f q μ ^ r := by
  have he := eLpNorm_norm_rpow (p := p) f h.aestronglyMeasurable hr
  rw [hp] at he
  exact ⟨memLp_iff.mpr (he.trans_lt (ENNReal.rpow_lt_top_of_nonneg hr.le h.ne)),
    by rw [lpNorm, he, ← ENNReal.toReal_rpow]; rfl⟩

private lemma interpolate {f : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp f 5 μ) :
    lpNorm f (5 / 2) μ ≤ lpNorm f 2 μ ^ (2 / 3 : ℝ) * lpNorm f 5 μ ^ (1 / 3 : ℝ) := by
  let _ : ENNReal.HolderTriple 3 15 (5 / 2) := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  obtain ⟨ha, ea⟩ := norm_power (p := 3) (r := 2 / 3) (by norm_num) (by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_ofReal]) hf
  obtain ⟨hb, eb⟩ := norm_power (p := 15) (r := 1 / 3) (by norm_num) (by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_ofReal]) hg
  have h := norm_mul (r := 5 / 2) ha hb
  rw [ea, eb] at h
  have e : (fun x => ‖f x‖ ^ (2 / 3 : ℝ)) * (fun x => ‖f x‖ ^ (1 / 3 : ℝ)) =
      fun x => ‖f x‖ := by
    funext x
    rw [Pi.mul_apply, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  rwa [e, lpNorm_norm hf.aestronglyMeasurable] at h

omit [InnerProductSpace ℝ V] in
private lemma norm_dom {p : ℝ≥0∞} {f : α → V} {g : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    MemLp f p μ ∧ lpNorm f p μ ≤ c * lpNorm g p μ := by
  refine ⟨hg.of_le_mul hf h, ?_⟩
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.ne)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h p)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hle

private lemma time_factor {u : Lp V 2 ν} (hu : EnergyBound i u U)
    (hs : ∀ x, s x =ᵐ[μ] i x) (q : V →L[ℝ] Lp ℝ (5 / 2) μ) (hq : ∀ x, q x =ᵐ[μ] i x) :
    MemLp (fun t => ‖q (u t)‖) 6 ν ∧
    lpNorm (fun t => ‖q (u t)‖) 6 ν ≤ ‖s‖ ^ (1 / 3 : ℝ) * U := by
  have hU := (norm_nonneg _).trans hu.1
  obtain ⟨hm, he⟩ := norm_power (p := 6) (r := 1 / 3) (by norm_num) (by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_ofReal]) (Lp.memLp u)
  have hb : ∀ᵐ t ∂ν, ‖‖q (u t)‖‖ ≤
      (U ^ (2 / 3 : ℝ) * ‖s‖ ^ (1 / 3 : ℝ)) * ‖‖u t‖ ^ (1 / 3 : ℝ)‖ := by
    filter_upwards [hu.2] with t ht
    have hp := interpolate (Lp.memLp (i (u t))) ((Lp.memLp (s (u t))).ae_eq (hs _))
    unfold lpNorm at hp
    rw [← eLpNorm_congr_ae (hq _) (p := 5 / 2), ← eLpNorm_congr_ae (hs _) (p := 5),
      ← Lp.norm_def, ← Lp.norm_def, ← Lp.norm_def] at hp
    rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc,
      ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact hp.trans (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) ht (by norm_num))
      (Real.rpow_le_rpow (norm_nonneg _) (s.le_opNorm _) (by norm_num))
      (by positivity) (by positivity))
  obtain ⟨hv, hv'⟩ := norm_dom (by positivity) (q.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable u) |>.norm) hm hb
  refine ⟨hv, hv'.trans ?_⟩
  rw [he, lpNorm, ← Lp.norm_def]
  calc
    _ ≤ (U ^ (2 / 3 : ℝ) * ‖s‖ ^ (1 / 3 : ℝ)) * U ^ (1 / 3 : ℝ) := by gcongr; exact hu.1
    _ = _ := by
      rw [mul_comm (U ^ _), mul_assoc, ← Real.rpow_add_of_nonneg hU (by norm_num) (by norm_num)]
      norm_num

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma intermediate (hs : ∀ x, s x =ᵐ[μ] i x) :
    ∃ q : V →L[ℝ] Lp ℝ (5 / 2) μ, ∀ x, q x =ᵐ[μ] i x := by
  have hp : (5 : ℝ≥0∞) / 2 ≤ 5 := by
    rw [ENNReal.div_le_iff (by simp) (by simp)]
    norm_num
  have hm (x : V) := (Lp.memLp (s x)).mono_exponent hp
  let l : V →ₗ[ℝ] Lp ℝ (5 / 2) μ :=
    { toFun := fun x => (hm x).toLp (s x)
      map_add' := fun x y => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by rw [map_add]; exact Lp.coeFn_add _ _)
      map_smul' := fun c x => by
        change _ = c • (hm x).toLp (s x)
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by rw [map_smul]; exact Lp.coeFn_smul _ _) }
  have hl (x : V) : ‖l x‖ ≤ (‖s‖ * μ.real univ ^ (1/5 : ℝ)) * ‖x‖ := by
    have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (Lp.aestronglyMeasurable (s x))
    norm_num at he
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))) he
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_def] at h
    change ‖(hm x).toLp (s x)‖ ≤ _
    rw [Lp.norm_toLp, mul_right_comm]
    exact h.trans (mul_le_mul_of_nonneg_right (s.le_opNorm _) (by positivity))
  exact ⟨l.mkContinuous _ hl, fun x => ((hm x).coeFn_toLp).trans (hs x)⟩

variable [CompleteSpace V] [SecondCountableTopology V]

omit [IsFiniteMeasure μ] [SecondCountableTopology V] in
private lemma slices (i : V →L[ℝ] Lp ℝ 2 μ) (s : V →L[ℝ] Lp ℝ 5 μ)
    (q : V →L[ℝ] Lp ℝ (5 / 2) μ) (hs : ∀ x, s x =ᵐ[μ] i x) (hq : ∀ x, q x =ᵐ[μ] i x)
    (hA : 0 ≤ A) : ∃ L : ℝ, 0 ≤ L ∧ ∀ a : ℝ × α → ℝ, Measurable a → (∀ p, |a p| ≤ A) →
      ∃ B : ℝ → V →L[ℝ] V →L[ℝ] V, (∀ t x y z, ⟪B t x y, z⟫ =
        ∫ r, a (t, r) * (i x r * i y r) * i z r ∂μ) ∧
      ∀ t x y, ‖B t x y‖ ≤ L * (‖q x‖ * ‖q y‖) := by
  let _ : ENNReal.HolderTriple (5 / 2) (5 / 2) (5 / 4) := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  let _ : ENNReal.HolderConjugate (5 / 4) 5 := by
    rw [ENNReal.holderConjugate_iff]
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  let m := ContinuousLinearMap.mul ℝ ℝ
  let J : Lp ℝ (5 / 4) μ →L[ℝ] StrongDual ℝ V :=
    (s.precomp ℝ) ∘L m.lpPairing μ (5 / 4) 5
  let R : StrongDual ℝ V →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P := R ∘L J
  refine ⟨‖P‖ * A, by positivity, ?_⟩
  intro a ha haA
  have ha' (t : ℝ) : Measurable (fun r => a (t, r)) :=
    ha.comp (measurable_const.prodMk measurable_id)
  have hab (t : ℝ) : ∀ᵐ r ∂μ, ‖a (t, r)‖ ≤ A :=
    Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact haA _
  have hm (t : ℝ) := memLp_top_of_bound (ha' t).aestronglyMeasurable A (hab t)
  let b := fun t => (hm t).toLp (fun r => a (t, r))
  have hb (t : ℝ) : ‖b t‖ ≤ A := by
    change ‖(hm t).toLp _‖ ≤ A
    rw [Lp.norm_toLp, eLpNorm_exponent_top (hm t).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
      (hab t))).trans_eq (ENNReal.toReal_ofReal hA)
  let Q : V →L[ℝ] V →L[ℝ] Lp ℝ (5 / 4) μ :=
    (m.holderL μ (5 / 2) (5 / 2) (5 / 4)).bilinearComp q q
  let F (t : ℝ) := P ∘L (m.holderL μ ∞ (5 / 4) (5 / 4) (b t))
  let B : ℝ → V →L[ℝ] V →L[ℝ] V := fun t => ((F t).postcomp V) ∘L Q
  refine ⟨B, ?_, ?_⟩
  · intro t x y z
    change ⟪(InnerProductSpace.toDual ℝ V).symm (J (b t • (q x • q y : Lp ℝ (5 / 4) μ))), z⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]
    change m.lpPairing μ (5 / 4) 5 (b t • (q x • q y : Lp ℝ (5 / 4) μ)) (s z) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 5 / 4) (b t) (q x • q y : Lp ℝ (5 / 4) μ),
      Lp.coeFn_lpSMul (r := 5 / 4) (q x) (q y), (hm t).coeFn_toLp, hq x, hq y, hs z]
      with r h₁ h₂ h₃ hx hy hz
    change b t r = a (t, r) at h₃
    simp only [h₁, h₂, Pi.mul_apply, smul_eq_mul, h₃, hx, hy, hz, m,
      ContinuousLinearMap.mul_apply']
  · intro t x y
    change ‖P (b t • (q x • q y : Lp ℝ (5 / 4) μ))‖ ≤ _
    rw [mul_assoc]
    refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (Lp.norm_smul_le _ _).trans
      (mul_le_mul (hb t) (Lp.norm_smul_le _ _) (norm_nonneg _) hA)

omit [IsFiniteMeasure ν] in
private lemma measurable_product {a : ℝ × α → ℝ} (ha : Measurable a)
    {B : ℝ → V →L[ℝ] V →L[ℝ] V} (hb : ∀ t x y z, ⟪B t x y, z⟫ =
      ∫ r, a (t, r) * (i x r * i y r) * i z r ∂μ) (u v : Lp V 2 ν) :
    StronglyMeasurable (fun t => B t (u t) (v t)) := by
  borelize V
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq V
  let e : V → ℕ → ℝ := fun x n => ⟪x, d n⟫
  have he : Continuous e := continuous_pi fun n => continuous_id.inner continuous_const
  have hi : Injective e := by
    intro x y h
    have h' : (fun z => ⟪x, z⟫) = fun z => ⟪y, z⟫ :=
      hd.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) h
    exact ext_inner_right ℝ (congrFun h')
  have hm (p : V × V) : StronglyMeasurable (fun t => B t p.1 p.2) := by
    apply Measurable.stronglyMeasurable
    apply (he.measurableEmbedding hi).measurable_comp_iff.mp
    refine Measurable.of_eval fun n => ?_
    change Measurable (fun t => ⟪B t p.1 p.2, d n⟫)
    simp_rw [hb]
    have h (x : V) : Measurable (fun p : ℝ × α => i x p.2) :=
      (Lp.stronglyMeasurable (i x)).measurable.comp measurable_snd
    have h' := (ha.mul ((h p.1).mul (h p.2)) |>.mul (h (d n))).stronglyMeasurable
    exact h'.integral_prod_right'.measurable
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun p : V × V => fun t => B t p.1 p.2) (fun t => (B t).continuous₂) hm
  exact h.comp_measurable (((Lp.stronglyMeasurable u).measurable.prodMk
    (Lp.stronglyMeasurable v).measurable).prodMk measurable_id)

omit [InnerProductSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V] in
private lemma time_product {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ} (hf : MemLp f 6 ν)
    (hg : MemLp g 6 ν) {w : ℝ → V} (hw : StronglyMeasurable w)
    (h : ∀ t, ‖w t‖ ≤ L * ‖f t * g t‖) :
    ∃ b : Lp V 2 ν, b =ᵐ[ν] w ∧ ‖b‖ ≤ L * ν.real univ ^ (1 / 6 : ℝ) *
      (lpNorm f 6 ν * lpNorm g 6 ν) := by
  let _ : ENNReal.HolderTriple 6 6 3 := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have hp : (2 : ℝ≥0∞) ≤ 3 := by norm_num
  have hm : MemLp (f * g) 3 ν := hf.mul hg
  obtain ⟨hb, hbn⟩ := norm_dom hL hw.aestronglyMeasurable (hm.mono_exponent hp)
    (Filter.Eventually.of_forall h)
  refine ⟨hb.toLp w, hb.coeFn_toLp, ?_⟩
  have hd := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm.aestronglyMeasurable
  norm_num at hd
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hm.ne
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))) hd
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at he
  rw [Lp.norm_toLp, mul_right_comm, mul_assoc]
  refine hbn.trans (mul_le_mul_of_nonneg_left (he.trans ?_) hL)
  exact mul_le_mul_of_nonneg_right (norm_mul hf hg) (by positivity)

/-- Given compatible spatial `L²` and `L⁵` maps from a separable Hilbert space `V` on a
finite measure space, every jointly a.e. measurable coefficient bounded a.e. by `A ≥ 0`
on a finite time measure times space gives a bilinear dual product. Its `L²` time norm
is at most a uniform constant times the sixth root of the time mass and the two energy
bounds. The pairing formula holds for almost every time and all spatial arguments. -/
public theorem exists_reaction_product (hs : ∀ x, s x =ᵐ[μ] i x) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ℝ × α → ℝ),
      AEStronglyMeasurable a (ν.prod μ) → (∀ᵐ p ∂ν.prod μ, |a p| ≤ A) →
      ∃ B : ℝ → V →L[ℝ] V →L[ℝ] V, (∀ᵐ t ∂ν, ∀ x y z, ⟪B t x y, z⟫ =
        ∫ r, a (t, r) * (i x r * i y r) * i z r ∂μ) ∧
      ∀ (u v : Lp V 2 ν) (U W : ℝ), EnergyBound i u U → EnergyBound i v W →
        ∃ b : Lp V 2 ν, (∀ᵐ t ∂ν, b t = B t (u t) (v t)) ∧
          ‖b‖ ≤ C * ν.real univ ^ (1 / 6 : ℝ) * U * W := by
  obtain ⟨q, hq⟩ := intermediate hs
  obtain ⟨L, hL, h⟩ := slices i s q hs hq hA
  refine ⟨L * (‖s‖ ^ (1 / 3 : ℝ)) ^ 2, by positivity, ?_⟩
  intro ν _ a ha haA
  let a' := ha.mk a
  let c := fun p => max (-A) (min A (a' p))
  have hc : Measurable c :=
    measurable_const.max (measurable_const.min ha.stronglyMeasurable_mk.measurable)
  have hca : c =ᵐ[ν.prod μ] a := by
    filter_upwards [ha.ae_eq_mk, haA] with p hp hpa
    exact (show max (-A) (min A (a' p)) = a p by
      rw [show a' p = a p from hp.symm, min_eq_right (abs_le.mp hpa).2,
        max_eq_right (abs_le.mp hpa).1])
  obtain ⟨B, hB, hBn⟩ := h c hc fun p => abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨B, ?_, fun u v U W hu hv => ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod hca] with t ht
    intro x y z
    rw [hB]
    exact integral_congr_ae (ht.mono fun r hr =>
      congrArg (fun v => v * (i x r * i y r) * i z r) hr)
  · obtain ⟨fu, bu⟩ := time_factor hu hs q hq
    obtain ⟨fv, bv⟩ := time_factor hv hs q hq
    obtain ⟨b, hb, hbn⟩ := time_product hL fu fv (measurable_product hc hB u v)
      (fun t => by simpa [Real.norm_eq_abs] using hBn t (u t) (v t))
    refine ⟨b, hb, hbn.trans ?_⟩
    have hu0 := (norm_nonneg _).trans hu.1
    have hv0 := (norm_nonneg _).trans hv.1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul bu bv lpNorm_nonneg (by positivity))
      (by positivity : 0 ≤ L * ν.real univ ^ (1 / 6 : ℝ))).trans_eq ?_
    ring

omit [CompleteSpace V] [SecondCountableTopology V] [IsFiniteMeasure μ] in
private lemma complement {u : Lp V 2 ν} (hu : EnergyBound i u U) (k : V)
    (ht : ν.real univ ≤ 1) : EnergyBound i (Lp.const 2 ν k - u) (‖k‖ + ‖i k‖ + U) := by
  constructor
  · have h := (Lp.norm_const_le 2 ν k).trans (mul_le_of_le_one_right (norm_nonneg k)
      (Real.rpow_le_one measureReal_nonneg ht (by positivity)))
    exact (norm_sub_le _ _).trans (add_le_add (h.trans (le_add_of_nonneg_right
      (norm_nonneg _))) hu.1)
  · filter_upwards [Lp.coeFn_sub (Lp.const 2 ν k) u, Lp.coeFn_const 2 ν k, hu.2]
      with t he hk ht'
    rw [he, Pi.sub_apply, hk, Function.const_apply, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (le_add_of_nonneg_left (norm_nonneg _)) ht')

private lemma small_time (C K D M : ℝ) : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
    t ≤ 1 ∧ C * t ^ (1 / 6 : ℝ) * (D * (K + 1)) * (M + D * (K + 1)) ≤ 1 ∧
    C * t ^ (1 / 6 : ℝ) * D * (M + 2 * (D * (K + 1))) ≤ 1 / 2 := by
  let p := fun t : ℝ => C * t ^ (1 / 6 : ℝ) * (D * (K + 1)) * (M + D * (K + 1))
  let q := fun t : ℝ => C * t ^ (1 / 6 : ℝ) * D * (M + 2 * (D * (K + 1)))
  have hr : Continuous (fun t : ℝ => C * t ^ (1 / 6 : ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hp : Continuous p := (hr.mul continuous_const).mul continuous_const
  have hq : Continuous q := (hr.mul continuous_const).mul continuous_const
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 ∧ p t < 1 ∧ q t < 1 / 2 :=
    (gt_mem_nhds zero_lt_one).and ((hp.continuousAt.eventually (gt_mem_nhds
      (show p 0 < 1 by norm_num [p, Real.zero_rpow]))).and
      (hq.continuousAt.eventually (gt_mem_nhds (show q 0 < 1 / 2 by norm_num [q, Real.zero_rpow]))))
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε/2, half_pos hε, fun t ht => ?_⟩
  have ht' : t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hε)
  obtain ⟨h₁, h₂, h₃⟩ := h ht'
  exact ⟨h₁.le, h₂.le, h₃.le⟩

omit [IsFiniteMeasure μ] [SecondCountableTopology V] in
private lemma forcing_fixed_point {C K D : ℝ} (hD : 0 ≤ D)
    (k : V) (B : ℝ → V →L[ℝ] V →L[ℝ] V)
    (H : ∀ (u v : Lp V 2 ν) (U W : ℝ), EnergyBound i u U → EnergyBound i v W →
      ∃ b : Lp V 2 ν, (∀ᵐ t ∂ν, b t = B t (u t) (v t)) ∧ ‖b‖ ≤ C * U * W)
    (ht : ν.real univ ≤ 1)
    (hself : C * (D * (K + 1)) * (‖k‖ + ‖i k‖ + D * (K + 1)) ≤ 1)
    (hlip : C * D * (‖k‖ + ‖i k‖ + 2 * (D * (K + 1))) ≤ 1 / 2)
    (solve : Lp V 2 ν → Lp V 2 ν)
    (hsolve : ∀ f, EnergyBound i (solve f) (D * (K + ‖f‖)))
    (hdiff : ∀ f g, EnergyBound i (solve f - solve g) (D * ‖f - g‖)) :
    ∃ f : Lp V 2 ν, ‖f‖ ≤ 1 ∧ ∀ᵐ t ∂ν, f t = B t (solve f t) (k - solve f t) := by
  let M := ‖k‖ + ‖i k‖
  let U := D * (K + 1)
  let S := closedBall (0 : Lp V 2 ν) 1
  have hb (f : Lp V 2 ν) (hf : f ∈ S) : EnergyBound i (solve f) U := by
    have hn : ‖f‖ ≤ 1 := by simpa [S] using hf
    have h : D * (K + ‖f‖) ≤ U := mul_le_mul_of_nonneg_left (by gcongr) hD
    exact ⟨(hsolve f).1.trans h, (hsolve f).2.mono fun _ hx => hx.trans h⟩
  have he (f : S) : ∃ b : Lp V 2 ν, (∀ᵐ t ∂ν, b t = B t (solve f t) (k - solve f t)) ∧
      ‖b‖ ≤ 1 := by
    obtain ⟨b, hbe, hbn⟩ := H _ _ _ _ (hb f f.2) (complement (hb f f.2) k ht)
    refine ⟨b, ?_, hbn.trans hself⟩
    filter_upwards [hbe, Lp.coeFn_sub (Lp.const 2 ν k) (solve f), Lp.coeFn_const 2 ν k]
      with t ht hsub hk
    rw [ht, hsub, Pi.sub_apply, hk, Function.const_apply]
  choose F hF hn using he
  let G : S → S := fun f => ⟨F f, by simpa [S] using hn f⟩
  have hc : ContractingWith (1 / 2) G := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    obtain ⟨b, eb, nb⟩ := H _ _ _ _ (hdiff f g) (complement (hb f f.2) k ht)
    obtain ⟨d, ed, nd⟩ := H _ _ _ _ (hb g g.2) (hdiff f g)
    have hsub : F f - F g = b - d := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (F f) (F g), Lp.coeFn_sub b d, hF f, hF g, eb, ed,
        Lp.coeFn_sub (solve f) (solve g), Lp.coeFn_sub (Lp.const 2 ν k) (solve f),
        Lp.coeFn_const 2 ν k] with t h₁ h₂ hf hg hb hd hu hv hk
      simp only [h₁, h₂, Pi.sub_apply, hf, hg, hb, hd, hu, hv, hk, Function.const_apply,
        map_sub, sub_apply]
      abel
    change dist (F f) (F g) ≤ _ * dist (f : Lp V 2 ν) (g : Lp V 2 ν)
    rw [dist_eq_norm, dist_eq_norm, hsub]
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (norm_sub_le _ _).trans ((add_le_add nb nd).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
    dsimp [U, M]
    exact le_of_eq (by ring)
  have : Nonempty S := ⟨⟨0, by simp [S]⟩⟩
  have : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  let f := hc.fixedPoint G
  have hfix : F f = (f : Lp V 2 ν) := congrArg Subtype.val (hc.fixedPoint_isFixedPt (f := G))
  exact ⟨f, hfix ▸ hn f, hfix ▸ hF f⟩

/-- For compatible `L²` and `L⁵` maps on a finite measure space from a separable Hilbert
space `V`, and a vector representing one, the Fisher–KPP forcing has a fixed point of norm
at most one for all sufficiently small finite time masses. The horizon is uniform over
a.e. measurable coefficients bounded a.e. by `A` and solution maps with energy estimates
`D (K + ‖f‖)` and `D ‖f - g‖` for the path and its differences, where `K` is real and `A,D ≥ 0`. -/
public theorem exists_reaction_fixed_point (hs : ∀ x, s x =ᵐ[μ] i x) {k : V}
    (hk : i k =ᵐ[μ] fun _ => 1) {K D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ δ > 0, ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν.real univ ≤ δ →
      ∀ (a : ℝ × α → ℝ), AEStronglyMeasurable a (ν.prod μ) → (∀ᵐ p ∂ν.prod μ, |a p| ≤ A) →
      ∀ solve : Lp V 2 ν → Lp V 2 ν, (∀ f, EnergyBound i (solve f) (D * (K + ‖f‖))) →
      (∀ f g, EnergyBound i (solve f - solve g) (D * ‖f - g‖)) →
      ∃ f : Lp V 2 ν, ‖f‖ ≤ 1 ∧ ∀ᵐ t ∂ν, ∀ z, ⟪f t, z⟫ =
        ∫ r, a (t, r) * i (solve f t) r * (1 - i (solve f t) r) * i z r ∂μ := by
  obtain ⟨C, -, h⟩ := exists_reaction_product hs hA
  obtain ⟨δ, hδ, hsmall⟩ := small_time C K D (‖k‖ + ‖i k‖)
  refine ⟨δ, hδ, ?_⟩
  intro ν _ ht a ha hbound solve hsolve hdiff
  obtain ⟨h1, h2, h3⟩ := hsmall _ ⟨measureReal_nonneg, ht⟩
  obtain ⟨B, hB, hprod⟩ := h ν a ha hbound
  obtain ⟨f, hf, he⟩ := forcing_fixed_point hD k B hprod h1 h2 h3
    solve hsolve hdiff
  refine ⟨f, hf, ?_⟩
  filter_upwards [he, hB] with t hft hBt
  intro z
  rw [hft, hBt, map_sub]
  refine integral_congr_ae ?_
  filter_upwards [hk, Lp.coeFn_sub (i k) (i (solve f t))] with r hkr hr
  simp only [hr, Pi.sub_apply, hkr, mul_assoc]

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

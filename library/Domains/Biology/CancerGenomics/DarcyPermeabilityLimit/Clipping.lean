/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Trace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Analysis.FunctionalAnalysis.DunfordPettis
import MathlibExt.Analysis.FunctionalAnalysis.EberleinSmulian

/-!
# Weak extraction with two pressure exponents

Use weak compactness in scalar `L¹` on the cylinder, rather than assuming a bound on the
pressure in `L²` in time. The Dunford–Pettis theorem supplies the truncation argument. Each
mixed-norm ball is convex and closed for strong `L¹` convergence, so all bounds pass to the
same weak limit.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.FunctionalAnalysis.DunfordPettisWanted (dunford_pettis_compactness)
open MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted (eberlein_smulian)
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

local notation "X" => E 3
local notation "Z" => ℝ × X

variable {μ : Measure ℝ} {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {q C : ℝ≥0∞}

omit [IsFiniteMeasure μ] in
private theorem slice_norm_congr {f g : Z → ℝ} (h : f =ᵐ[μ.prod ν] g) :
    (fun t => eLpNorm (fun x => f (t, x)) 2 ν) =ᵐ[μ]
      fun t => eLpNorm (fun x => g (t, x)) 2 ν := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht using eLpNorm_congr_ae ht

omit [IsFiniteMeasure μ] in
private theorem slice_norm_measurable (f : Lp ℝ 1 (μ.prod ν)) :
    Measurable fun t => eLpNorm (fun x => f (t, x)) 2 ν :=
  measurable_slice_norm ν (w := fun t x => f (t, x)) (Lp.stronglyMeasurable f).measurable

omit [IsFiniteMeasure μ] in
private theorem fatou_slices {f : ℕ → ℝ → ℝ≥0∞} {g : ℝ → ℝ≥0∞} (hq : 1 ≤ q)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hb : ∀ n, eLpNorm (f n) q μ ≤ C)
    (h : ∀ᵐ t ∂μ, g t ≤ liminf (fun n => f n t) atTop) : eLpNorm g q μ ≤ C := by
  by_cases htop : q = ⊤
  · subst q
    simp only [eLpNorm_exponent_top hg.aestronglyMeasurable,
      eLpNorm_exponent_top (hf _).aestronglyMeasurable, eLpNormEssSup, eNorm_eq_self] at hb ⊢
    exact (essSup_mono_ae h).trans ((ENNReal.essSup_liminf_le f).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hb)))
  have hq₀ := (zero_lt_one.trans_le hq).ne'
  have hr := ENNReal.toReal_pos hq₀ htop
  have he {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
      eLpNorm w q μ ≤ C ↔ (∫⁻ t, w t ^ q.toReal ∂μ) ≤ C ^ q.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ htop hw.aestronglyMeasurable,
      ← ENNReal.rpow_le_rpow_iff hr, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr.ne',
      ENNReal.rpow_one]
    rfl
  apply (he hg).mpr
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le'
    (u := atTop) (fun n => ((hf n).pow_const q.toReal).aemeasurable)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => (he (hf n)).mp (hb n))))
  filter_upwards [h] with t ht
  refine (ENNReal.rpow_le_rpow ht hr.le).trans_eq ?_
  let e := (ENNReal.strictMono_rpow_of_pos hr).orderIsoOfSurjective _
    (ENNReal.rpow_left_bijective hr.ne').2
  exact e.liminf_apply (by isBoundedDefault) (by isBoundedDefault)
    (by isBoundedDefault) (by isBoundedDefault)

private theorem convex_slices (μ : Measure ℝ) (ν : Measure X)
    [IsFiniteMeasure ν] (hq : 1 ≤ q) (C : ℝ≥0∞) :
    Convex ℝ {f : Lp ℝ 1 (μ.prod ν) |
      eLpNorm (fun t => eLpNorm (fun x => f (t, x)) 2 ν) q μ ≤ C} := by
  intro f hf g hg a b ha hb hab
  let N := fun (v : Lp ℝ 1 (μ.prod ν)) t => eLpNorm (fun x => v (t, x)) 2 ν
  have he := slice_norm_congr ((Lp.coeFn_add (a • f) (b • g)).trans
    ((Lp.coeFn_smul a f).add (Lp.coeFn_smul b g)))
  have hq₀ := zero_lt_one.trans_le hq
  change eLpNorm (N (a • f + b • g)) q μ ≤ C
  calc
    _ ≤ eLpNorm ((fun t => ‖a‖ₑ * N f t) + (fun t => ‖b‖ₑ * N g t)) q μ := by
      refine eLpNorm_mono_eNorm_ae (slice_norm_measurable _).aestronglyMeasurable ?_
      filter_upwards [he] with t ht
      dsimp only [N, Pi.add_apply, Pi.smul_apply]
      rw [eNorm_eq_self, eNorm_eq_self, ht]
      let v := fun x => f (t, x)
      let w := fun x => g (t, x)
      change eLpNorm (a • v + b • w) 2 ν ≤ _
      refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq ?_
      rw [eLpNorm_const_smul, eLpNorm_const_smul]
    _ ≤ ‖a‖ₑ * eLpNorm (N f) q μ + ‖b‖ₑ * eLpNorm (N g) q μ := by
      refine (eLpNorm_add_le hq).trans_eq ?_
      rw [eLpNorm_const_mul_ennreal_of_pos hq₀, eLpNorm_const_mul_ennreal_of_pos hq₀]
    _ ≤ ‖a‖ₑ * C + ‖b‖ₑ * C := add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hg _)
    _ = C := by
      rw [← add_mul, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

private theorem closed_slices (μ : Measure ℝ) (ν : Measure X)
    [IsFiniteMeasure ν] (hq : 1 ≤ q) (C : ℝ≥0∞) :
    IsClosed {f : Lp ℝ 1 (μ.prod ν) |
      eLpNorm (fun t => eLpNorm (fun x => f (t, x)) 2 ν) q μ ≤ C} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf h
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine fatou_slices hq (fun n => slice_norm_measurable (f (ns n)))
    (slice_norm_measurable g) (fun n => hf (ns n)) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with t ht
  have hm (w : Lp ℝ 1 (μ.prod ν)) : AEStronglyMeasurable (fun x => w (t, x)) ν :=
    (Lp.stronglyMeasurable w).comp_measurable (measurable_const.prodMk measurable_id)
      |>.aestronglyMeasurable
  exact Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => hm (f (ns n))) _ (hm g) ht

omit [IsFiniteMeasure μ] in
/-- A weak `L¹` limit on the product of a time measure and a finite spatial measure in three
dimensions inherits any common `L^q` bound on the spatial `L²` norms, for `1 ≤ q ≤ ∞`. -/
public theorem weak_slice_bound {f : ℕ → Lp ℝ 1 (μ.prod ν)} {g : Lp ℝ 1 (μ.prod ν)}
    (hw : Tendsto (fun n => toWeakSpace ℝ _ (f n)) atTop (𝓝 (toWeakSpace ℝ _ g)))
    (hq : 1 ≤ q) (hb : ∀ n, eLpNorm (fun t => eLpNorm (fun x => f n (t, x)) 2 ν) q μ ≤ C) :
    eLpNorm (fun t => eLpNorm (fun x => g (t, x)) 2 ν) q μ ≤ C := by
  let S := {w : Lp ℝ 1 (μ.prod ν) | eLpNorm (fun t => eLpNorm (fun x => w (t, x)) 2 ν) q μ ≤ C}
  have hc : IsClosed (toWeakSpace ℝ _ '' S) := by
    rw [← closure_eq_iff_isClosed, ← (convex_slices μ ν hq C).toWeakSpace_closure ℝ,
      (closed_slices μ ν hq C).closure_eq]
  obtain ⟨w, hw', he⟩ := hc.mem_of_tendsto hw
    (Eventually.of_forall fun n => mem_image_of_mem _ (show f n ∈ S from hb n))
  exact (toWeakSpace ℝ _).injective he ▸ (show w ∈ S from hw')

/-! ### Scalar extraction on the cylinder -/

omit [IsFiniteMeasure μ] in
/-- For an almost everywhere strongly measurable real field on a product of time and
three-dimensional space with finite spatial measure, the `L^q` norm on the product equals the
iterated `L^q` norm for every finite nonzero exponent. -/
public theorem cylinder_norm_eq {w : Z → ℝ} (hw : AEStronglyMeasurable w (μ.prod ν))
    (hq : q ≠ 0) (hfin : q ≠ ⊤) :
    eLpNorm w q (μ.prod ν) = eLpNorm (fun t => eLpNorm (fun x => w (t, x)) q ν) q μ := by
  let F := fun z => ‖w z‖ₑ ^ q.toReal
  have hm : AEMeasurable F (μ.prod ν) := hw.eNorm.pow_const _
  have he : (fun t => eLpNorm (fun x => w (t, x)) q ν) =ᵐ[μ]
      fun t => (∫⁻ x, F (t, x) ∂ν) ^ (1 / q.toReal) := by
    filter_upwards [hw.prodMk_left] with t ht
    exact eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hfin ht
  rw [eLpNorm_congr_ae he, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hfin hw,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hfin
      (hm.lintegral_prod_right'.pow_const _).aestronglyMeasurable, lintegral_prod _ hm]
  simp only [F, eNorm_eq_self, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (ENNReal.toReal_pos hq hfin).ne', ENNReal.rpow_one]

omit [IsFiniteMeasure μ] in
private theorem scalar_bound {w : Z → ℝ} (hw : AEStronglyMeasurable w (μ.prod ν))
    (hq : 1 < q) (h₂ : q ≤ 2) :
    eLpNorm w q (μ.prod ν) ≤ ν univ ^ (1 / q.toReal - 1 / 2 : ℝ) *
      eLpNorm (fun t => eLpNorm (fun x => w (t, x)) 2 ν) q μ := by
  have hp := zero_lt_one.trans hq
  have ht : q ≠ ⊤ := (h₂.trans_lt (by simp)).ne
  have hmeas : AEStronglyMeasurable (fun t => eLpNorm (fun x => w (t, x)) q ν) μ := by
    refine (((hw.eNorm.pow_const q.toReal).lintegral_prod_right'.pow_const
      (1 / q.toReal)).aestronglyMeasurable).congr ?_
    filter_upwards [hw.prodMk_left] with t h using
      (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' ht h).symm
  rw [cylinder_norm_eq hw hp.ne' ht, ← eLpNorm_const_mul_ennreal_of_pos hp]
  apply eLpNorm_mono_eNorm_ae hmeas
  filter_upwards with t
  simpa only [eNorm_eq_self, ENNReal.toReal_ofNat, mul_comm] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := fun x => w (t, x)) (μ := ν) h₂ hp

private theorem uniform_integrability {α : Type} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {w : ℕ → α → ℝ}
    (hq : 1 < q) (hfin : q ≠ ⊤) (hC : C ≠ ⊤) (hb : ∀ n, eLpNorm (w n) q ρ ≤ C) :
    UniformIntegrable w 1 ρ := by
  let a := 1 - 1 / q.toReal
  have hl : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hfin).mpr hq
  have ha : 0 < a := sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt zero_lt_one hl)
  have he (n) (σ : Measure α) (hs : σ ≤ ρ) : eLpNorm (w n) 1 σ ≤ C * σ univ ^ a := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := w n) (μ := σ) hq.le
      zero_lt_one
    rw [ENNReal.toReal_one, div_one] at h
    exact h.trans (mul_le_mul_left ((eLpNorm_mono_measure _ hs).trans (hb n)) _)
  refine ⟨?_, (iSup_le fun n => he n ρ le_rfl).trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg ha.le (measure_ne_top _ _))))⟩
  have h : Tendsto (fun r : ℝ≥0∞ => C * r ^ a) (𝓝 0) (𝓝 0) := by
    have hi : Tendsto (fun z : ℝ≥0∞ => z) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [ENNReal.zero_rpow_of_pos ha, mul_zero] using
      ENNReal.Tendsto.const_mul (hi.ennrpow_const a) (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro r
  refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => ?_
  have hh := he n (ρ.restrict s) Measure.restrict_le_self
  rw [Measure.restrict_apply_univ] at hh
  exact hh.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hs ha.le) _)

private theorem weak_pairing {α : Type} [MeasurableSpace α] {ρ : Measure α} {w : ℕ → α → ℝ}
    (hw : ∀ n, MemLp (w n) 1 ρ)
    {g : Lp ℝ 1 ρ}
    (h : Tendsto (fun n => toWeakSpace ℝ _ ((hw n).toLp (w n))) atTop (𝓝 (toWeakSpace ℝ _ g)))
    {ψ : α → ℝ} (hψ : MemLp ψ ⊤ ρ) :
    Tendsto (fun n => ∫ z, w n z * ψ z ∂ρ) atTop (𝓝 (∫ z, g z * ψ z ∂ρ)) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let L := (B.lpPairing ρ 1 ⊤).flip (hψ.toLp ψ)
  have hc : Continuous (fun u : WeakSpace ℝ (Lp ℝ 1 ρ) => L ((toWeakSpace ℝ _).symm u)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ _).flip L
  have he (v : Lp ℝ 1 ρ) : L v = ∫ z, v z * ψ z ∂ρ := by
    change B.lpPairing ρ 1 ⊤ v (hψ.toLp ψ) = _
    rw [B.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with z hz
    rw [hz]
    rfl
  rw [← he]
  refine ((hc.tendsto _).comp h).congr' (Eventually.of_forall fun n => ?_)
  change L ((hw n).toLp (w n)) = _
  rw [he]
  exact integral_congr_ae ((hw n).coeFn_toLp.mul (EventuallyEq.refl _ _))

/-- On a finite measure space, a sequence of real functions with a uniform finite `L^q`
bound for `1 < q < ∞` is uniformly integrable in `L¹` and has a weakly convergent `L¹`
subsequence. Pairings with every essentially bounded test converge along that subsequence.
This combines `dunford_pettis_compactness` with `eberlein_smulian`. -/
public theorem extract_scalar {α : Type} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {w : ℕ → α → ℝ} (hq : 1 < q) (hfin : q ≠ ⊤) (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (w n) q ρ ≤ C) :
    ∃ (hui : UniformIntegrable w 1 ρ) (ns : ℕ → ℕ), StrictMono ns ∧ ∃ g : Lp ℝ 1 ρ,
      Tendsto (fun j => toWeakSpace ℝ _ ((hui.memLp (ns j)).toLp (w (ns j))))
        atTop (𝓝 (toWeakSpace ℝ _ g)) ∧
      ∀ ψ : α → ℝ, MemLp ψ ⊤ ρ → Tendsto (fun j => ∫ z, w (ns j) z * ψ z ∂ρ)
        atTop (𝓝 (∫ z, g z * ψ z ∂ρ)) := by
  have hui := uniform_integrability hq hfin hC hb
  let u := fun n => (hui.memLp n).toLp (w n)
  let e := toWeakSpace ℝ (Lp ℝ 1 ρ)
  have hs : IsSeqCompact (closure (e '' range u)) :=
    eberlein_smulian.mp ((dunford_pettis_compactness w hui.memLp).mp hui)
  obtain ⟨y, -, ns, hns, hy⟩ := hs (x := fun n => e (u n))
    (fun n => subset_closure (mem_image_of_mem e (mem_range_self n)))
  let g := e.symm y
  have h : Tendsto (fun j => e (u (ns j))) atTop (𝓝 (e g)) := by
    rw [show e g = y from e.apply_symm_apply _]
    exact hy
  exact ⟨hui, ns, hns, g, h, fun _ hψ =>
    weak_pairing (w := w ∘ ns) (fun j => hui.memLp (ns j)) h hψ⟩

/-- On a product of finite measures on time and three-dimensional space, a sequence of
jointly almost everywhere strongly measurable fields bounded in `L^q(L²)` for `1 < q ≤ 2`
has a subsequence converging against all essentially bounded tests to a measurable field.
The sequence and limit are integrable on the product.
The same field inherits every uniform `L^r(L²)` bound of this subsequence for `1 ≤ r ≤ ∞`.
The extraction uses `dunford_pettis_compactness` and `eberlein_smulian` in scalar `L¹`. -/
public theorem extract_mixed {w : ℕ → Z → ℝ} (hw : ∀ n, AEStronglyMeasurable (w n) (μ.prod ν))
    (hq : 1 < q) (h₂ : q ≤ 2) (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (fun t => eLpNorm (fun x => w n (t, x)) 2 ν) q μ ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ g : Z → ℝ, Measurable g ∧
      (∀ n, MemLp (w n) 1 (μ.prod ν)) ∧ MemLp g 1 (μ.prod ν) ∧
      (∀ ψ : Z → ℝ, MemLp ψ ⊤ (μ.prod ν) →
        Tendsto (fun j => ∫ z, w (ns j) z * ψ z ∂μ.prod ν) atTop
          (𝓝 (∫ z, g z * ψ z ∂μ.prod ν))) ∧
      ∀ r A : ℝ≥0∞, 1 ≤ r →
        (∀ j, eLpNorm (fun t => eLpNorm (fun x => w (ns j) (t, x)) 2 ν) r μ ≤ A) →
        eLpNorm (fun t => eLpNorm (fun x => g (t, x)) 2 ν) r μ ≤ A := by
  have hfin : q ≠ ⊤ := (h₂.trans_lt (by simp)).ne
  have hq₀ := zero_lt_one.trans hq
  have he : 0 ≤ 1 / q.toReal - 1 / (2 : ℝ) := by
    have hle := ENNReal.toReal_mono (by simp) h₂
    rw [ENNReal.toReal_ofNat] at hle
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (ENNReal.toReal_pos hq₀.ne' hfin) hle)
  obtain ⟨hui, ns, hns, g, h, hp⟩ := extract_scalar (w := w) hq hfin (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top ν univ)) hC)
    (fun n => (scalar_bound (hw n) hq h₂).trans (mul_le_mul_right (hb n) _))
  refine ⟨ns, hns, g, (Lp.stronglyMeasurable g).measurable, hui.memLp, Lp.memLp g, hp, ?_⟩
  intro r A hr hA
  refine weak_slice_bound (g := g) h hr (fun j => ?_)
  exact (eLpNorm_congr_ae (slice_norm_congr (hui.memLp (ns j)).coeFn_toLp)).le.trans (hA j)

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Slices
import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compactness in time for the scalar pairings

Taking a backwards primitive of a time test recovers the initial datum as well as the
evolution. No pointwise representative of the given time-dependent field is assumed to be
continuous.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.WeakMollification
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal ContDiff

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

local notation "X" => E 3
local notation "Field3" => ℝ → X → ℝ
local notation "Idx" => Fin 3 → ℕ

variable {T : ℝ} {c : ℝ} {f g : ℝ → ℝ}

local notation "τ" => volume.restrict (Ioo 0 T)

private theorem backwards_test (hT : 0 < T) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ Ioo 0 T) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Iio T ∧
      θ 0 = (∫ r, ρ r ∂τ) ∧ ∀ t ∈ Ioo 0 T,
        θ t = (∫ r in Ioi t, ρ r ∂τ) ∧ deriv θ t = -ρ t := by
  let G := fun t => ∫ s in t..T, ρ s
  have hG (t : ℝ) : HasDerivAt G (-ρ t) t :=
    intervalIntegral.integral_hasDerivAt_left (hρ.continuous.intervalIntegrable _ _)
      (hρ.continuous.stronglyMeasurableAtFilter _ _) hρ.continuous.continuousAt
  have hd : ContDiff ℝ ∞ G := by
    rw [contDiff_infty_iff_deriv, show deriv G = -ρ from funext fun t => (hG t).deriv]
    exact ⟨fun t => (hG t).differentiableAt, hρ.neg⟩
  let b : ContDiffBump (0 : ℝ) := ⟨T + 1, T + 2, by positivity, by linarith⟩
  have he {t : ℝ} (ht : t ∈ Icc 0 T) : (⇑b * G) =ᶠ[𝓝 t] G := by
    have hb : t ∈ ball (0 : ℝ) b.rIn := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
      exact ht.2.trans_lt (lt_add_one T)
    filter_upwards [b.eventuallyEq_one_of_mem_ball hb] with s h
    simp [h]
  refine ⟨⇑b * G, b.contDiff.mul hd, b.hasCompactSupport.mul_right, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hmax⟩ := (hc.isCompact.insert 0).exists_isGreatest (insert_nonempty _ _)
    have hrT : r < T := (mem_insert_iff.mp hr).elim (fun h => h ▸ hT) (fun h => (hs h).2)
    refine (closure_minimal ?_ isClosed_Iic).trans (Iic_subset_Iio.mpr hrT)
    intro t ht
    by_contra hle
    have htr : r < t := lt_of_not_ge hle
    have hz : G t = 0 := by
      have eq : EqOn ρ (fun _ => 0) (uIcc t T) := by
        intro s hs'
        have hrs := (lt_min htr hrT).trans_le hs'.1
        exact image_eq_zero_of_notMem_tsupport fun h => hrs.not_ge (hmax (mem_insert_of_mem _ h))
      rw [show G t = _ from intervalIntegral.integral_congr eq, intervalIntegral.integral_zero]
    exact ht (by simp [hz])
  · rw [(he (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)).eq_of_nhds]
    unfold G
    rw [intervalIntegral.integral_of_le hT.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  · intro t ht
    have he' := he (Ioo_subset_Icc_self ht)
    refine ⟨?_, he'.deriv_eq.trans (hG t).deriv⟩
    rw [he'.eq_of_nhds, Measure.restrict_restrict measurableSet_Ioi, inter_comm,
      Ioo_inter_Ioi, max_eq_right ht.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact intervalIntegral.integral_of_le ht.2.le

private theorem primitive_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] (hg : Integrable g μ)
    (c : ℝ) : Integrable (fun t => c + ∫ s in Iio t, g s ∂μ) μ := by
  let A := {p : ℝ × ℝ | p.2 < p.1}
  have hm : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have h := ((hg.comp_snd μ).indicator hm).integral_prod_left
  have he (t : ℝ) : (∫ s, A.indicator (fun p => g p.2) (t, s) ∂μ) = ∫ s in Iio t, g s ∂μ := by
    rw [← integral_indicator measurableSet_Iio]
    exact integral_congr_ae (Eventually.of_forall fun s => by
      by_cases hs : s < t <;> simp [A, hs])
  exact ((integrable_const c).add h).congr
    (Eventually.of_forall fun t => congrArg (c + ·) (he t))

private theorem triangle_integral {μ : Measure ℝ} [IsFiniteMeasure μ] (hg : Integrable g μ)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ μ) :
    (∫ s, (∫ t in Ioi s, ρ t ∂μ) * g s ∂μ) = ∫ t, ρ t * (∫ s in Iio t, g s ∂μ) ∂μ := by
  let A := {p : ℝ × ℝ | p.1 < p.2}
  have hm : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  let F := fun s t => A.indicator (fun p => g p.1 * ρ p.2) (s, t)
  have h : Integrable (Function.uncurry F) (μ.prod μ) := (hg.mul_prod hρ).indicator hm
  refine Eq.trans ?_ ((integral_integral_swap h).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [← integral_mul_const, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      by_cases ht : s < t <;> simp [F, A, ht, mul_comm])
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_indicator measurableSet_Iio]
    exact integral_congr_ae (Eventually.of_forall fun s => by
      by_cases ht : s < t <;> simp [F, A, ht, mul_comm])

private theorem scalar_primitive (hT : 0 < T) (hf : Integrable f τ) (hg : Integrable g τ)
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
      -(∫ t in Ioo 0 T, deriv θ t * f t) - θ 0 * c = ∫ t in Ioo 0 T, θ t * g t) :
    f =ᵐ[τ] fun t => c + ∫ s in Iio t, g s ∂τ := by
  let p := fun t => c + ∫ s in Iio t, g s ∂τ
  have hp : Integrable p τ := primitive_integrable hg c
  have hz : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → (f - p) t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hf.sub hp).locallyIntegrable)
    intro ρ hρ hc hs
    obtain ⟨θ, hd, hk, ht, he, hdθ⟩ := backwards_test hT hρ hc hs
    have hρ' : MemLp ρ ⊤ τ := hρ.continuous.memLp_of_hasCompactSupport hc
    have hi (w : ℝ → ℝ) (hw : Integrable w τ) : Integrable (fun t => ρ t * w t) τ :=
      hρ'.integrable_mul (memLp_one_iff_integrable.mpr hw)
    have hleft : (∫ t, deriv θ t * f t ∂τ) = -(∫ t, ρ t * f t ∂τ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
      rw [(hdθ t hmem).2, neg_mul]
    have hright : (∫ t, θ t * g t ∂τ) = ∫ t, ρ t * (∫ s in Iio t, g s ∂τ) ∂τ := by
      rw [← triangle_integral hg (hρ'.integrable le_top)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
      rw [(hdθ t hmem).1]
    have hid := h θ hd hk ht
    rw [hleft, neg_neg, he, hright] at hid
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) (fun t hn => by
      rw [show ρ t = 0 from image_eq_zero_of_notMem_tsupport (fun h => hn (hs h)), zero_smul])]
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
    rw [integral_sub (hi f hf) (hi p hp)]
    have hi' : Integrable (fun t => ∫ s in Iio t, g s ∂τ) τ := by
      simpa using primitive_integrable hg 0
    simp only [p, mul_add]
    rw [integral_add ((hρ'.integrable le_top).mul_const c) (hi _ hi'), integral_mul_const]
    linarith
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hz] with t ht
  exact sub_eq_zero.mp ht

variable {s C : ℝ≥0∞} {F G : ℕ → ℝ → ℝ}

private theorem strong_of_bounded_ae (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : Integrable f μ)
    (hF : ∀ n, Integrable (F n) μ) (hg : Integrable g μ)
    (hweak : ∀ A : Set ℝ, MeasurableSet A →
      Tendsto (fun n => ∫ t in A, F n t ∂μ) atTop (𝓝 (∫ t in A, f t ∂μ)))
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 (g t)))
    {B : ℝ} (hb : ∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ B) :
    Tendsto (fun n => ∫ t, (F n t - f t) ^ 2 ∂μ) atTop (𝓝 0) := by
  have he : f =ᵐ[μ] g := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf hg fun A hA _ => ?_
    exact tendsto_nhds_unique (hweak A hA)
      (tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun n => (hF n).aestronglyMeasurable.restrict) (integrable_const _)
        (fun n => ae_restrict_of_ae (hb n)) (ae_restrict_of_ae hlim))
  have hl : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
    filter_upwards [he, hlim] with t ht h using ht.symm ▸ h
  have hlb : ∀ᵐ t ∂μ, ‖f t‖ ≤ B := by
    filter_upwards [ae_all_iff.mpr hb, hl] with t ht h
    exact le_of_tendsto h.norm (Eventually.of_forall ht)
  rw [← integral_zero ℝ ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (B + B) ^ 2)
    (fun n => ((hF n).aemeasurable.sub hf.aemeasurable).pow_const 2 |>.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [hb n, hlb] with t ht ht'
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ht ht')) _
  · filter_upwards [hl] with t ht
    simpa using (ht.sub_const (f t)).pow 2

private theorem primitive_subsequence (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : 1 < s) (htop : s ≠ ⊤) (hC : C ≠ ⊤) (hb : ∀ n, eLpNorm (G n) s μ ≤ C) (c : ℝ) :
    ∃ (ns : ℕ → ℕ), StrictMono ns ∧ ∃ g : ℝ → ℝ, Integrable g μ ∧ ∃ B : ℝ,
      (∀ t, Tendsto (fun j => c + ∫ r in Iio t, G (ns j) r ∂μ) atTop (𝓝 (g t))) ∧
      ∀ j t, ‖c + ∫ r in Iio t, G (ns j) r ∂μ‖ ≤ B := by
  obtain ⟨hui, ns, hns, y, -, hy⟩ := extract_scalar hs htop hC hb
  let B := ⨆ i, eLpNorm (G i) 1 μ
  refine ⟨ns, hns, _, primitive_integrable ((Lp.memLp y).integrable le_rfl) c,
    ‖c‖ + B.toReal, fun t => ?_, fun j t => ?_⟩
  · have hp := hy ((Iio t).indicator fun _ => (1 : ℝ))
      ((memLp_const _).indicator measurableSet_Iio.nullMeasurableSet)
    have e (v : ℝ → ℝ) : (∫ r, v r * (Iio t).indicator (fun _ => (1 : ℝ)) r ∂μ) =
        ∫ r in Iio t, v r ∂μ := by
      rw [← integral_indicator measurableSet_Iio]
      exact integral_congr_ae (Eventually.of_forall fun r => by
        by_cases h : r ∈ Iio t <;> simp only [h, indicator_of_mem, indicator_of_notMem,
          mul_one, mul_zero, not_false_eq_true])
    simp_rw [e] at hp
    exact hp.const_add c
  · have hm := hui.memLp (ns j)
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_le_integral (hm.integrable le_rfl).norm
        (Eventually.of_forall fun _ => norm_nonneg _)).trans ?_)
    rw [integral_norm_eq_lintegral_eNorm hm.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    exact ENNReal.toReal_mono hui.iSup_eLpNorm_lt.ne (le_iSup (fun n => eLpNorm (G n) 1 μ) _)

/-- Let integrable functions on a finite positive time interval converge against indicators
of all measurable time sets to an integrable function. If their scalar weak time identities
have one initial value and derivatives uniformly bounded in `L^s`, `1 < s < ∞`, the integrals
of the squared differences tend to zero. The smooth compact time tests have support below
`T` and may be nonzero at zero. -/
public theorem scalar_time_compactness (hT : 0 < T) (hs : 1 < s) (htop : s ≠ ⊤) (hC : C ≠ ⊤)
    (hf : Integrable f τ) (hF : ∀ n, Integrable (F n) τ) (hb : ∀ n, eLpNorm (G n) s τ ≤ C)
    (hweak : ∀ A : Set ℝ, MeasurableSet A →
      Tendsto (fun n => ∫ t in A, F n t ∂τ) atTop (𝓝 (∫ t in A, f t ∂τ)))
    (h : ∀ n, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
      -(∫ t in Ioo 0 T, deriv θ t * F n t) - θ 0 * c = ∫ t in Ioo 0 T, θ t * G n t) :
    Tendsto (fun n => ∫ t, (F n t - f t) ^ 2 ∂τ) atTop (𝓝 0) := by
  have he (n) : F n =ᵐ[τ] fun t => c + ∫ r in Iio t, G n r ∂τ := by
    have hm : MemLp (G n) s τ := (hb n).trans_lt (lt_top_iff_ne_top.mpr hC)
    exact scalar_primitive hT (hF n) (hm.integrable hs.le) (h n)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, g, hg, B, ht, hB⟩ := primitive_subsequence τ (G := G ∘ ns) hs htop hC
    (fun j => hb (ns j)) c
  refine ⟨ms, strong_of_bounded_ae τ (F := fun j => F (ns (ms j))) (B := B) hf
    (fun _ => hF _) hg (fun A hA => (hweak A hA).comp (hns.comp hms.tendsto_atTop)) ?_ ?_⟩
  · filter_upwards [ae_all_iff.mpr he] with t hte
    exact (ht t).congr' (Eventually.of_forall fun j => (hte (ns (ms j))).symm)
  · intro j
    filter_upwards [he (ns (ms j))] with t ht
    rw [ht]
    exact hB j t

/-! ### Spatial test functions and the dual time bound -/

open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates (mixedDeriv_single)

variable {Ω : Set X} {ℓ : ℝ≥0∞} {ζ : X → ℝ} {D : Idx → X → ℝ}
  {w : ℕ → Field3} {u : Field3} {u₀ : X → ℝ} {d : ℕ → ℝ → (X → ℝ) → ℝ}

local notation "σ" => volume.restrict Ω

private theorem first_index {m : Idx} (hm : ∑ i, m i ≤ 1) :
    m = 0 ∨ ∃ i, m = Pi.single i 1 := by
  rw [Fin.sum_univ_three] at hm
  by_cases h₀ : m 0 = 1
  · right; refine ⟨0, ?_⟩
    ext i; fin_cases i <;> simp <;> omega
  by_cases h₁ : m 1 = 1
  · right; refine ⟨1, ?_⟩
    ext i; fin_cases i <;> simp <;> omega
  by_cases h₂ : m 2 = 1
  · right; refine ⟨2, ?_⟩
    ext i; fin_cases i <;> simp <;> omega
  left
  ext i; fin_cases i <;> simp <;> omega

private theorem test_partial (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (i : Fin 3) :
    IsWeakDerivOn Ω (Pi.single i 1) ζ (partialDeriv i ζ) := by
  have hζ' : Continuous (partialDeriv i ζ) :=
    (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨hζ.continuous.locallyIntegrable.locallyIntegrableOn _,
    hζ'.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  rintro φ ⟨hφ, hcφ, hs⟩
  have hφ' : Continuous (partialDeriv i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : tsupport (partialDeriv i φ) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ _).trans hs
  rw [mixedDeriv_single,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun x => ζ x * partialDeriv i φ x)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hd h)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun x => partialDeriv i ζ x * φ x)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero])]
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := ζ) (g := φ) (v := EuclideanSpace.single i (1 : ℝ)) (μ := volume)
    ((hζ'.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left)
    ((hζ.continuous.mul hφ').integrable_of_hasCompactSupport hc.mul_right)
    ((hζ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hζ.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  simpa [partialDeriv] using he

/-- Every smooth compactly supported function on ambient three-dimensional space has its
classical partials as a first-order Sobolev witness on any set and for every exponent. -/
public theorem smooth_witness (Ω : Set X) (ℓ : ℝ≥0∞) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) : IsSobolevWitness 1 ℓ Ω ζ (fun m => mixedDeriv m ζ) := by
  have hm : MemLp ζ ℓ (volume.restrict Ω) := hζ.continuous.memLp_of_hasCompactSupport hc
  refine ⟨hm, fun m h => ?_⟩
  rcases first_index h with rfl | ⟨i, rfl⟩
  · have e (φ : X → ℝ) : mixedDeriv 0 φ = φ := by
      simp [mixedDeriv, show List.finRange 3 = [0, 1, 2] by decide]
    have hl : LocallyIntegrableOn ζ Ω := hζ.continuous.locallyIntegrable.locallyIntegrableOn Ω
    simp only [e]
    exact ⟨hm, hl, hl, fun φ _ => by simp [e]⟩
  · simp only [mixedDeriv_single]
    exact ⟨((hζ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _), test_partial hζ hc i⟩

private theorem normalize_witness (h : IsSobolevWitness 1 ℓ Ω ζ D) :
    ∃ a : ℝ, 0 < a ∧ IsSobolevWitness 1 ℓ Ω (a • ζ) (a • D) ∧
      witnessSobolevNorm 1 ℓ Ω (a • D) ≤ 1 := by
  let N := witnessSobolevNorm 1 ℓ Ω D
  have hN : N ≠ ⊤ := ENNReal.sum_ne_top.mpr fun m hm =>
    (h.2 m (Finset.mem_filter.mp hm).2).1.eLpNorm_ne_top
  let a := (N + 1)⁻¹.toReal
  have hne : N + 1 ≠ 0 := by simp
  have hn : (N + 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hne
  have ha : 0 < a := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨hN, ENNReal.one_ne_top⟩)) hn
  refine ⟨a, ha, ⟨h.1.const_smul a, fun m hm => ?_⟩, ?_⟩
  · obtain ⟨hg, h₁, h₂, htest⟩ := h.2 m hm
    refine ⟨hg.const_smul a, h₁.smul a, h₂.smul a, fun φ hφ => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, htest φ hφ]
    ring
  · unfold witnessSobolevNorm
    simp only [Pi.smul_apply, eLpNorm_const_smul, ← Finset.mul_sum]
    change ‖a‖ₑ * N ≤ 1
    rw [← ofReal_norm, Real.norm_of_nonneg ha.le, ENNReal.ofReal_toReal hn]
    exact (mul_le_mul_right (le_self_add : N ≤ N + 1) _).trans (ENNReal.inv_mul_le_one _)

private theorem unit_time_pair (hT : 0 < T) (hΩ : IsBoundedC3Domain Ω)
    (hs : 1 < s) (htop : s ≠ ⊤) (hC : C ≠ ⊤) (h : FieldLimit τ σ w u)
    (hw : ∀ n, IsWeakTimeDerivDual ℓ s Ω T (w n) u₀ (d n))
    (hb : ∀ n, eLpNorm (fun t => dualNorm ℓ Ω fun f _ => d n t f) s τ ≤ C)
    (hζ : IsSobolevWitness 1 ℓ Ω ζ D) (hbd : MemLp ζ ⊤ σ) (h₁ : witnessSobolevNorm 1 ℓ Ω D ≤ 1) :
    Tendsto (fun n => ∫ t in Ioo 0 T,
      ((∫ x in Ω, w n t x * ζ x) - (∫ x in Ω, u t x * ζ x)) ^ 2) atTop (𝓝 0) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have hi {v : Field3} (hv : MemLp (Function.uncurry v) 1 (Measure.prod τ σ)) :
      Integrable (fun t => ∫ x in Ω, v t x * ζ x) τ :=
    (hv.integrable_mul (hbd.comp_snd τ)).integral_prod_left
  refine scalar_time_compactness (F := fun n t => ∫ x in Ω, w n t x * ζ x)
    (f := fun t => ∫ x in Ω, u t x * ζ x) (G := fun n t => d n t ζ)
    (c := ∫ x in Ω, u₀ x * ζ x) hT hs htop hC (hi h.limit) (fun n => hi (h.terms n)) ?_
    (fun _ hA => h.set_pair hA hbd) (fun n => (hw n).2.2.2.2.2.2 ζ D hζ)
  intro n
  refine le_trans (eLpNorm_mono_eNorm ((hw n).2.2.2.2.1 ζ D hζ) ?_) (hb n)
  intro t
  rw [eNorm_eq_self]
  exact le_iSup_of_le ζ (le_iSup_of_le D (le_iSup_of_le hζ (le_iSup_of_le h₁ le_rfl)))

/-- Suppose the cylinder fields on a bounded three-dimensional `C³` domain and a positive
time interval converge against bounded tests and have a common initial value in their weak
time identities. A uniform `L^s` bound on their time derivative dual norms, for `1 < s < ∞`,
implies convergence in square mean in time when paired with any essentially bounded
first-order Sobolev test of the corresponding spatial exponent. -/
public theorem FieldLimit.strong_pair (h : FieldLimit τ σ w u) (hT : 0 < T)
    (hΩ : IsBoundedC3Domain Ω) (hs : 1 < s) (htop : s ≠ ⊤) (hC : C ≠ ⊤)
    (hw : ∀ n, IsWeakTimeDerivDual ℓ s Ω T (w n) u₀ (d n))
    (hb : ∀ n, eLpNorm (fun t => dualNorm ℓ Ω fun f _ => d n t f) s τ ≤ C)
    (hζ : IsSobolevWitness 1 ℓ Ω ζ D) (hbd : MemLp ζ ⊤ σ) :
    Tendsto (fun n => ∫ t in Ioo 0 T,
      ((∫ x in Ω, w n t x * ζ x) - (∫ x in Ω, u t x * ζ x)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨a, ha, hm, hn⟩ := normalize_witness hζ
  have ht := unit_time_pair hT hΩ hs htop hC h hw hb hm (hbd.const_smul a) hn
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (w _ _ _) a, mul_left_comm (u _ _) a,
    integral_const_mul, ← mul_sub, mul_pow] at ht
  have hne : a ^ 2 ≠ 0 := pow_ne_zero _ ha.ne'
  have h' := ht.const_mul (a ^ 2)⁻¹
  rw [mul_zero] at h'
  exact h'.congr' (Eventually.of_forall fun _ => inv_mul_cancel_left₀ hne _)

/-! ### Approximation by finitely many spatial tests -/

open scoped RealInnerProductSpace

private theorem pair_inner {ν : Measure X} {a b : X → ℝ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    ⟪ha.toLp a, hb.toLp b⟫ = ∫ x, a x * b x ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

private theorem pair_square {ν : Measure X} {a b : X → ℝ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    (∫ x, a x * b x ∂ν) ^ 2 ≤ (∫ x, a x ^ 2 ∂ν) * ∫ x, b x ^ 2 ∂ν := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ)
    (ha.toLp a) (hb.toLp b)) 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq (ha.toLp a), ← real_inner_self_eq_norm_sq (hb.toLp b),
    pair_inner, pair_inner, pair_inner, Real.norm_eq_abs, sq_abs] at h
  simpa only [sq] using h

private theorem sample_average (hΩ : IsBoundedC3Domain Ω) (p : Profile) {U : Set X}
    (hU : IsCompact U) {r : ℝ} (hr : 0 < r)
    (hin : ∀ z ∈ U, ∀ v ∈ ball p.center p.radius, z + r • v ∈ Ω) :
    ∃ S : Finset (X → ℝ), (∀ φ ∈ S, IsTestFunctionOn Ω φ) ∧
      ∀ f : X → ℝ, MemLp f 2 σ → ∀ x ∈ U,
        (p.average r f x) ^ 2 ≤ 2 * (volume.real Ω * r * (∫ y in Ω, f y ^ 2) +
          ∑ φ ∈ S, (∫ y in Ω, f y * φ y) ^ 2) := by
  classical
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let K := inward_kernel p.density r
  obtain ⟨hd, hc, -⟩ := inward_kernel_properties p.smooth p.compact p.nonneg p.mass hr
  let k := fun z y => K (z - y)
  have hk (z) (hz : z ∈ U) : IsTestFunctionOn Ω (k z) :=
    ⟨hd.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft z),
      inward_kernel_supported hr (hin z hz) p.supported⟩
  obtain ⟨δ, hδ, hd'⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hd.continuous) (Real.sqrt r) (Real.sqrt_pos.mpr hr)
  obtain ⟨s, hs, hfin, hcov⟩ := hU.finite_cover_balls hδ
  let S := hfin.toFinset.image k
  refine ⟨S, ?_, fun f hf x hx => ?_⟩
  · intro φ hφ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hφ
    exact hk z (hs (hfin.mem_toFinset.mp hz))
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcov hx)
  have hks (j) (hj : j ∈ U) : MemLp (k j) 2 σ :=
    (hk j hj).1.continuous.memLp_of_hasCompactSupport (hk j hj).2.1
  have hK := (hks x hx).sub (hks z (hs hz))
  have hsq : (∫ y in Ω, ((k x - k z) y) ^ 2) ≤ volume.real Ω * r := by
    refine (integral_mono hK.integrable_sq (integrable_const r) ?_).trans_eq ?_
    · intro y
      have hle : ‖k x y - k z y‖ ≤ Real.sqrt r := by
        rw [← dist_eq_norm]
        exact (hd' (by rw [dist_sub_right]; exact hxz)).le
      simpa [Real.sq_sqrt hr.le] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    · rw [setIntegral_const, smul_eq_mul]
  have hdiff := (pair_square hf hK).trans (mul_le_mul_of_nonneg_left hsq
    (integral_nonneg fun _ => sq_nonneg _))
  simp only [Pi.sub_apply, mul_sub] at hdiff
  rw [integral_sub (f := fun y => f y * k x y) (g := fun y => f y * k z y)
    (hf.integrable_mul (hks x hx)) (hf.integrable_mul (hks z (hs hz)))] at hdiff
  have hmem : k z ∈ S := Finset.mem_image_of_mem k (hfin.mem_toFinset.mpr hz)
  have hz' := Finset.single_le_sum (f := fun φ => (∫ y in Ω, f y * φ y) ^ 2)
    (fun _ _ => sq_nonneg _) hmem
  rw [p.average_eq_setIntegral hr (hin x hx)]
  change (∫ y in Ω, f y * k x y) ^ 2 ≤ _
  linarith [sq_nonneg ((∫ y in Ω, f y * k x y) - 2 * (∫ y in Ω, f y * k z y))]

private theorem volume_growth (hΩ : IsBoundedC3Domain Ω) {U : Set X} (hU : MeasurableSet U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ∀ r > 0,
      ((volume.restrict Ω).restrict U).real (ball y r) ≤ B * r ^ 2 := by
  let V := volume.real (ball (0 : X) 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have ho : 0 ≤ volume.real Ω := ENNReal.toReal_nonneg
  refine ⟨V + volume.real Ω, add_nonneg hV ho, fun y r hr => ?_⟩
  rw [measureReal_restrict_apply measurableSet_ball, measureReal_restrict_apply
    (show MeasurableSet (ball y r ∩ U) from measurableSet_ball.inter ?_)]
  · rcases le_total r 1 with h | h
    · refine (measureReal_mono (inter_subset_left.trans inter_subset_left)
        measure_ball_lt_top.ne).trans ?_
      rw [Measure.real_def, Measure.addHaar_ball _ _ hr.le, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      change r ^ 3 * V ≤ _
      calc
        _ ≤ r ^ 2 * V := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr.le h (by decide)) hV
        _ ≤ _ := by rw [mul_comm]; gcongr; exact le_add_of_nonneg_right ho
    · refine (measureReal_mono inter_subset_right hΩ.2.1.measure_lt_top.ne).trans ?_
      exact (le_add_of_nonneg_left hV).trans (le_mul_of_one_le_right
        (add_nonneg hV ho) (one_le_pow₀ h))
  · exact hU

private theorem patch_samples (hΩ : IsBoundedC3Domain Ω) (p : Profile) {U : Set X}
    (hU : IsCompact U)
    (hin : ∀ z ∈ U, ∀ v ∈ ball p.center p.radius, ∀ r ∈ Ioc (0 : ℝ) 1, z + r • v ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      ∃ S : Finset (X → ℝ), (∀ φ ∈ S, IsTestFunctionOn Ω φ) ∧
        ∀ f : X → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          (∫ x in U, f x ^ 2 ∂σ) ≤ C * (r * ((∫ x in Ω, f x ^ 2) +
            ∑ i, ∫ x in Ω, (partialDeriv i f x) ^ 2) + ∑ φ ∈ S, (∫ x in Ω, f x * φ x) ^ 2) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let μ := (volume.restrict Ω).restrict U
  have hm := hU.measurableSet
  obtain ⟨B, hB, hg⟩ := volume_growth hΩ hm
  obtain ⟨A, hA, he⟩ := p.patch_estimates hB hg
    ((ae_restrict_mem hm).mono fun z hz => hin z hz)
  let V := volume.real Ω
  let W := μ.real univ
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  have hw : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨2 * A + 4 * W * (V + 1), by positivity, fun r hr => ?_⟩
  obtain ⟨S, hS, hs⟩ := sample_average hΩ p hU hr.1 (fun z hz v hv => hin z hz v hv r hr)
  refine ⟨S, hS, fun f hf hc => ?_⟩
  let P := ∑ φ ∈ S, (∫ y in Ω, f y * φ y) ^ 2
  let L := ∫ y in Ω, f y ^ 2
  let D := ∑ i, ∫ y in Ω, (partialDeriv i f y) ^ 2
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hfm : MemLp f 2 σ := hf.continuous.memLp_of_hasCompactSupport hc
  have hav : MemLp (p.average r f) 2 μ := by
    obtain ⟨hd, hk⟩ := p.smooth_average hr.1 hΩ hfm
    apply (hd.continuous.memLp_of_hasCompactSupport hk).ae_eq
    filter_upwards [ae_restrict_mem hm] with z hz
    apply integral_congr_ae
    filter_upwards with v
    by_cases h : v ∈ tsupport p.density
    · simp only [indicator_of_mem (hin z hz v (p.supported h) r hr)]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have hi : Integrable (fun x => (p.average r f x - f x) ^ 2) μ :=
    (hav.sub (hf.continuous.memLp_of_hasCompactSupport hc)).integrable_sq
  have hd (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (fun y => (partialDeriv i f y) ^ 2) σ := by
    have h : Continuous (partialDeriv i f) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (h.memLp_of_hasCompactSupport (p := 2) (hc.fderiv_apply ℝ _)).integrable_sq
  have herr := (he r hr f hf hc).1
  rw [integral_finsetSum _ hd] at herr
  let F := fun x => (p.average r f x - f x) ^ 2
  let M := 2 * (V * r * L + P)
  calc
    _ ≤ ∫ x, 2 * (F x + M) ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hi.add (integrable_const M)).const_mul 2) ?_
      filter_upwards [ae_restrict_mem hm] with x hx
      have h : (p.average r f x) ^ 2 ≤ M := hs f hfm x hx
      change f x ^ 2 ≤ 2 * ((p.average r f x - f x) ^ 2 + M)
      linarith [sq_nonneg (2 * p.average r f x - f x)]
    _ ≤ 2 * (A * r * D + W * M) := by
      rw [integral_const_mul, integral_add (f := F) hi (integrable_const M), integral_const,
        smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add herr le_rfl) (by norm_num)
    _ ≤ (2 * A + 4 * W * (V + 1)) * (r * (L + D) + P) := by
      have hr' := hr.1
      unfold M
      rw [← sub_nonneg]
      ring_nf
      positivity

private theorem smooth_samples (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      ∃ S : Finset (X → ℝ), (∀ φ ∈ S, IsTestFunctionOn Ω φ) ∧
        ∀ f : X → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          (∫ x in Ω, f x ^ 2) ≤ C * (r * ((∫ x in Ω, f x ^ 2) +
            ∑ i, ∫ x in Ω, (partialDeriv i f x) ^ 2) + ∑ φ ∈ S, (∫ x in Ω, f x * φ x) ^ 2) := by
  classical
  obtain ⟨s, r, hr, hcov, hin⟩ := exists_inward_cover hΩ
  let U := fun i : closure Ω => closure Ω ∩ closedBall i.val (r i)
  have hU (i) : IsCompact (U i) := hΩ.2.1.isCompact_closure.inter_right isClosed_closedBall
  have h (i) (hi : i ∈ s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∃ S : Finset (X → ℝ), (∀ φ ∈ S, IsTestFunctionOn Ω φ) ∧
        ∀ f : X → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          (∫ x in U i, f x ^ 2 ∂σ) ≤ C * (t * ((∫ x in Ω, f x ^ 2) +
            ∑ j, ∫ x in Ω, (partialDeriv j f x) ^ 2) + ∑ φ ∈ S, (∫ x in Ω, f x * φ x) ^ 2) := by
    obtain ⟨a, δ, hδ, hv⟩ := hin i hi
    apply patch_samples hΩ (Profile.inBall a hδ) (hU i)
    intro z hz v hv'
    exact hv z ⟨hz.1, closedBall_subset_ball (by linarith [hr i] : r i < 2 * r i) hz.2⟩
      v hv'
  choose! C hC hb using h
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg hC, fun t ht => ?_⟩
  choose! S hS he using fun i hi => hb i hi t ht
  refine ⟨s.biUnion S, fun φ hφ => ?_, fun f hf hc => ?_⟩
  · obtain ⟨i, hi, hφ⟩ := Finset.mem_biUnion.mp hφ
    exact hS i hi φ hφ
  let g := fun i => (U i).indicator (fun z => f z ^ 2)
  have hm : MemLp f 2 σ := hf.continuous.memLp_of_hasCompactSupport hc
  have hi (i) (_ : i ∈ s) : Integrable (g i) σ := hm.integrable_sq.indicator (hU i).measurableSet
  refine (integral_mono_ae hm.integrable_sq (integrable_finsetSum s hi) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with z hz
    obtain ⟨i, hi, hz'⟩ := mem_iUnion₂.mp (hcov (subset_closure hz))
    have hzi : z ∈ U i := ⟨subset_closure hz, ball_subset_closedBall hz'⟩
    refine le_trans (le_of_eq (indicator_of_mem hzi (fun z => f z ^ 2)).symm)
      (Finset.single_le_sum (f := fun j => g j z) ?_ hi)
    exact fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [integral_finsetSum s hi, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hsi => ?_
  rw [show (∫ x, g i x ∂σ) = _ from integral_indicator (hU i).measurableSet]
  refine (he i hsi f hf hc).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (hC i hsi))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem S hsi)
    fun _ _ _ => sq_nonneg _

/-- For each scale `r ∈ (0,1]` on a bounded three-dimensional `C³` domain, finitely many
smooth compact interior tests control the squared `L²` norm of every function with an `H¹`
witness. A nonnegative constant independent of `r` multiplies the entire sum of the squared
pairings and `r` times the total squared `L²` norms of the function and its first partials. -/
public theorem finite_test_bound (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      ∃ S : Finset (X → ℝ), (∀ φ ∈ S, IsTestFunctionOn Ω φ) ∧
        ∀ (f : X → ℝ) (D : Idx → X → ℝ), IsSobolevWitness 1 2 Ω f D →
          (∫ x in Ω, f x ^ 2) ≤ C * (r * ((∫ x in Ω, f x ^ 2) +
            ∑ i, ∫ x in Ω, (D (Pi.single i 1) x) ^ 2) + ∑ φ ∈ S, (∫ x in Ω, f x * φ x) ^ 2) := by
  obtain ⟨C, hC, h⟩ := smooth_samples hΩ
  obtain ⟨A, -, hA⟩ := smooth_approximation hΩ
  refine ⟨C, hC, fun r hr => ?_⟩
  obtain ⟨S, hS, hb⟩ := h r hr
  refine ⟨S, hS, fun f D hf => ?_⟩
  obtain ⟨hs, hv, hd⟩ := hA f D hf
  have hm (j) : MemLp (A j f) 2 σ := (hs j).1.continuous.memLp_of_hasCompactSupport (hs j).2
  have hsq {a : ℕ → X → ℝ} {b : X → ℝ} (ha : ∀ j, MemLp (a j) 2 σ) (hb : MemLp b 2 σ)
      (ht : Tendsto (fun j => eLpNorm (a j - b) 2 σ) atTop (𝓝 0)) :
      Tendsto (fun j => ∫ x in Ω, (a j x) ^ 2) atTop (𝓝 (∫ x in Ω, b x ^ 2)) := by
    have hp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ha b hb).mpr ht
    simpa only [pair_inner, ← sq] using hp.inner (𝕜 := ℝ) hp
  have hv' := hsq hm hf.1 hv
  have hd' (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :=
    hsq (a := fun j => partialDeriv i (A j f)) (fun j =>
      (((hs j).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hs j).2.fderiv_apply ℝ _)) (hf.2 (Pi.single i 1) (by simp)).1 (hd i)
  have hp (φ) (hφ : φ ∈ S) : Tendsto (fun j => (∫ x in Ω, A j f x * φ x) ^ 2) atTop
      (𝓝 ((∫ x in Ω, f x * φ x) ^ 2)) := by
    have hφ' : MemLp φ 2 σ := (hS φ hφ).1.continuous.memLp_of_hasCompactSupport (hS φ hφ).2.1
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ hf.1).mpr hv
    simpa only [pair_inner] using
      (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hφ'.toLp φ))).pow 2
  exact le_of_tendsto_of_tendsto hv' ((((hv'.add (tendsto_finsetSum _ hd')).const_mul r).add
    (tendsto_finsetSum S hp)).const_mul C) (Eventually.of_forall fun j => hb _ (hs j).1 (hs j).2)

/-! ### The estimate integrated over time -/

local notation "Q" => Measure.prod τ σ

private theorem square_integral {α : Type} [MeasurableSpace α] {μ : Measure α} {v : α → ℝ}
    (hv : MemLp v 2 μ) : (∫ z, v z ^ 2 ∂μ) = (eLpNorm v 2 μ).toReal ^ 2 := by
  rw [hv.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← one_div,
    ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem pairing_integrable (hΩ : IsBoundedC3Domain Ω)
    (hu : MemLp (Function.uncurry u) 2 Q) (hζ : MemLp ζ 2 σ) :
    Integrable (fun t => (∫ x in Ω, u t x * ζ x) ^ 2) τ := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have hm : Integrable (fun t => ∫ x in Ω, u t x * ζ x) τ :=
    (hu.integrable_mul (hζ.comp_snd τ)).integral_prod_left
  have hi : Integrable (fun t => ∫ x in Ω, u t x ^ 2) τ := hu.integrable_sq.integral_prod_left
  refine (hi.mul_const (∫ x in Ω, ζ x ^ 2)).mono'
    ((hm.aemeasurable.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [hu.aestronglyMeasurable.prodMk_left, hu.integrable_sq.prod_right_ae]
    with t ht ht'
  have hs : MemLp (u t) 2 σ := (memLp_two_iff_integrable_sq ht).mpr ht'
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pair_square hs hζ

private theorem integrated_samples (hΩ : IsBoundedC3Domain Ω) {G : Idx → Field3}
    (h : ∀ᵐ t ∂τ, IsSobolevWitness 1 2 Ω (u t) (fun m => G m t))
    (hu : MemLp (Function.uncurry u) 2 Q)
    (hd : ∀ i : Fin 3, MemLp (Function.uncurry (G (Pi.single i 1))) 2 Q)
    {A r : ℝ} {S : Finset (X → ℝ)} (hS : ∀ φ ∈ S, IsTestFunctionOn Ω φ)
    (he : ∀ (f : X → ℝ) (D : Idx → X → ℝ), IsSobolevWitness 1 2 Ω f D →
      (∫ x in Ω, f x ^ 2) ≤ A * (r * ((∫ x in Ω, f x ^ 2) +
        ∑ i, ∫ x in Ω, (D (Pi.single i 1) x) ^ 2) + ∑ φ ∈ S, (∫ x in Ω, f x * φ x) ^ 2)) :
    (∫ z, u z.1 z.2 ^ 2 ∂Q) ≤ A * (r * ((∫ z, u z.1 z.2 ^ 2 ∂Q) +
      ∑ i, ∫ z, G (Pi.single i 1) z.1 z.2 ^ 2 ∂Q) +
        ∑ φ ∈ S, ∫ t, (∫ x in Ω, u t x * φ x) ^ 2 ∂τ) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let E := fun (v : Field3) t => ∫ x in Ω, v t x ^ 2
  let P := fun (φ : X → ℝ) t => (∫ x in Ω, u t x * φ x) ^ 2
  let d := fun i => G (Pi.single i 1)
  have hi : Integrable (E u) τ := hu.integrable_sq.integral_prod_left
  have hj (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (E (d i)) τ :=
    (hd i).integrable_sq.integral_prod_left
  have hP (φ) (hφ : φ ∈ S) : Integrable (P φ) τ :=
    pairing_integrable hΩ hu ((hS φ hφ).1.continuous.memLp_of_hasCompactSupport (hS φ hφ).2.1)
  have heq (v : Field3) (hv : MemLp (Function.uncurry v) 2 Q) :
      (∫ t, E v t ∂τ) = ∫ z, v z.1 z.2 ^ 2 ∂Q :=
    (integral_prod (fun z => v z.1 z.2 ^ 2) hv.integrable_sq).symm
  let J := fun t => ∑ i, E (d i) t
  let L := fun t => ∑ φ ∈ S, P φ t
  have hJ : Integrable J τ := integrable_finsetSum _ hj
  have hL : Integrable L τ := integrable_finsetSum _ hP
  calc
    _ = ∫ t, E u t ∂τ := (heq u hu).symm
    _ ≤ ∫ t, A * (r * (E u t + J t) + L t) ∂τ := by
      apply integral_mono_ae hi ((((hi.add hJ).const_mul r).add hL).const_mul A)
      filter_upwards [h] with t ht using he _ _ ht
    _ = _ := by
      rw [integral_const_mul, integral_add (f := fun t => r * (E u t + J t))
        ((hi.add hJ).const_mul r) hL, integral_const_mul, integral_add hi hJ, heq u hu]
      unfold J L
      rw [integral_finsetSum _ hj, integral_finsetSum S hP]
      simp only [heq (d _) (hd _), d, P]

private theorem strong_from_tests (hΩ : IsBoundedC3Domain Ω) {G : ℕ → Idx → Field3}
    (h : ∀ n, ∀ᵐ t ∂τ, IsSobolevWitness 1 2 Ω (w n t) (fun m => G n m t))
    (hC : C ≠ ⊤) (hu : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ C)
    (hd : ∀ n, ∀ i : Fin 3, eLpNorm (Function.uncurry (G n (Pi.single i 1))) 2 Q ≤ C)
    (hp : ∀ ζ : X → ℝ, IsTestFunctionOn Ω ζ →
      Tendsto (fun n => ∫ t, (∫ x in Ω, w n t x * ζ x) ^ 2 ∂τ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (Function.uncurry (w n)) 2 Q) atTop (𝓝 0) := by
  obtain ⟨A, hA, htest⟩ := finite_test_bound hΩ
  let E₀ := C.toReal ^ 2 + ∑ _ : Fin 3, C.toReal ^ 2
  have hsq {v : ℝ × X → ℝ} (hv : eLpNorm v 2 Q ≤ C) : (∫ z, v z ^ 2 ∂Q) ≤ C.toReal ^ 2 := by
    rw [square_integral (show MemLp v 2 Q from hv.trans_lt (lt_top_iff_ne_top.mpr hC))]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hC hv) _
  have H : Tendsto (fun n => ∫ z, w n z.1 z.2 ^ 2 ∂Q) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
      hb.trans_le (integral_nonneg fun _ => sq_nonneg _), fun b hb => ?_⟩
    have ht : Tendsto (fun r : ℝ => A * (r * E₀)) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_mul, mul_zero] using (hid.mul_const E₀).const_mul A
    have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
    obtain ⟨r, hr, hrb⟩ := (hs.and (ht.eventually (gt_mem_nhds hb))).exists
    obtain ⟨S, hS, he⟩ := htest r hr
    have H := ((tendsto_finsetSum S (fun φ hφ => hp φ (hS φ hφ))).const_add (r * E₀)).const_mul A
    rw [Finset.sum_const_zero, add_zero] at H
    filter_upwards [H.eventually (gt_mem_nhds hrb)] with n hn
    have hi := integrated_samples (u := w n) (G := G n) hΩ (h n)
      ((hu n).trans_lt (lt_top_iff_ne_top.mpr hC))
      (fun i => (hd n i).trans_lt (lt_top_iff_ne_top.mpr hC)) hS he
    refine hi.trans_lt (lt_of_le_of_lt ?_ hn)
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (hsq (hu n)) (Finset.sum_le_sum fun i _ => hsq (hd n i))) hr.1.le) le_rfl) hA
  have ht := ENNReal.tendsto_ofReal H.sqrt
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hm : MemLp (Function.uncurry (w n)) 2 Q := (hu n).trans_lt (lt_top_iff_ne_top.mpr hC)
  simp only [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), ENNReal.toReal_ofNat,
    Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow, one_div]
  rfl

/-! ### Compactness of the fields and the first partials -/

variable {G : Idx → Field3} {Ds : ℕ → Idx → Field3} {k : ℕ}

private structure FirstBound (Ω : Set X) (T : ℝ) (u : Field3) (G : Idx → Field3) (A : ℝ≥0∞) :
    Prop where
  witness : ∀ᵐ t ∂volume.restrict (Ioo 0 T), IsSobolevWitness 1 2 Ω (u t) (fun m => G m t)
  value : eLpNorm (Function.uncurry u) 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) ≤ A
  partials : ∀ i : Fin 3, eLpNorm (Function.uncurry (G (Pi.single i 1))) 2
    (volume.restrict (Ioo 0 T ×ˢ Ω)) ≤ A

/-- For an `L²(H^k)` witness on a bounded three-dimensional domain with `C³` boundary,
the field and all its spatial derivatives through order `k` have cylinder `L²` norm bounded
by the same Bochner witness norm. -/
public theorem cylinder_bound (hΩ : IsBoundedC3Domain Ω) (h : IsBochnerSobolev k 2 2 Ω T u G) :
    eLpNorm (Function.uncurry u) 2 Q ≤ bochnerSobolevNorm k 2 2 Ω T G ∧
    ∀ m : Idx, ∑ i, m i ≤ k → eLpNorm (Function.uncurry (G m)) 2 Q ≤
      bochnerSobolevNorm k 2 2 Ω T G := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have he {v : Field3}
      (hv : AEStronglyMeasurable (Function.uncurry v) (volume.restrict (Ioo 0 T ×ˢ Ω))) :
      eLpNorm (Function.uncurry v) 2 Q = eLpNorm (fun t => eLpNorm (v t) 2 σ) 2 τ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hv
    exact cylinder_norm_eq hv (by norm_num) (by simp)
  obtain ⟨hw, hd⟩ := component_bound hΩ h
  exact ⟨(he h.1).le.trans hw, fun m hm => (he (h.2.1 m hm)).le.trans (hd m hm)⟩

private theorem first_bound (hΩ : IsBoundedC3Domain Ω) (h : IsBochnerSobolev (k + 1) 2 2 Ω T u G)
    (hb : bochnerSobolevNorm (k + 1) 2 2 Ω T G ≤ C) : FirstBound Ω T u G C := by
  obtain ⟨hv, hd⟩ := cylinder_bound hΩ h
  refine ⟨h.2.2.1.mono fun _ ht => ⟨ht.1, fun m hm => ht.2 m (hm.trans (by simp))⟩, ?_,
    fun i => ?_⟩
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hv.trans hb
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hd _ (by simp)).trans hb

private theorem first_bound_partial (hΩ : IsBoundedC3Domain Ω) (i : Fin 3)
    (h : IsBochnerSobolev (k + 2) 2 2 Ω T u G) (hb : bochnerSobolevNorm (k + 2) 2 2 Ω T G ≤ C) :
    FirstBound Ω T (G (Pi.single i 1)) (fun m => G (m + Pi.single i 1)) C := by
  have hd := (cylinder_bound hΩ h).2
  refine ⟨?_, ?_, fun j => ?_⟩
  · filter_upwards [h.2.2.1] with t ht
    have h' := partial_witness (k := k + 1) ht i
    exact ⟨h'.1, fun m hm => h'.2 m (hm.trans (by simp))⟩
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hd _ (by simp)).trans hb
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hd (Pi.single j 1 + Pi.single i 1) (by simp [Finset.sum_add_distrib])).trans hb

private theorem sub_witness {a b : X → ℝ} {P R : Idx → X → ℝ}
    (ha : IsSobolevWitness 1 2 Ω a P) (hb : IsSobolevWitness 1 2 Ω b R) :
    IsSobolevWitness 1 2 Ω (a - b) (P - R) := by
  refine ⟨ha.1.sub hb.1, fun m hm => ?_⟩
  obtain ⟨hP, hp⟩ := ha.2 m hm
  obtain ⟨hR, hr⟩ := hb.2 m hm
  refine ⟨hP.sub hR, hp.1.sub hr.1, hp.2.1.sub hr.2.1, fun φ hφ => ?_⟩
  have h := smooth_witness Ω 2 hφ.1 hφ.2.1
  have hd := (h.2 m hm).1
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (f := fun x => a x * mixedDeriv m φ x) (g := fun x => b x * mixedDeriv m φ x)
    (ha.1.integrable_mul hd) (hb.1.integrable_mul hd), integral_sub (f := fun x => P m x * φ x)
    (g := fun x => R m x * φ x) (hP.integrable_mul h.1) (hR.integrable_mul h.1),
    hp.2.2 φ hφ, hr.2.2 φ hφ, mul_sub]

private theorem strong_difference (hΩ : IsBoundedC3Domain Ω) {A : ℝ≥0∞}
    (hC : C ≠ ⊤) (hA : A ≠ ⊤) (hw : ∀ n, FirstBound Ω T (w n) (Ds n) C)
    (hu : FirstBound Ω T u G A)
    (hp : ∀ ζ : X → ℝ, IsTestFunctionOn Ω ζ →
      Tendsto (fun n => ∫ t, ((∫ x in Ω, w n t x * ζ x) - (∫ x in Ω, u t x * ζ x)) ^ 2 ∂τ)
        atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (Function.uncurry (w n) - Function.uncurry u) 2 Q) atTop (𝓝 0) := by
  let v := fun n => w n - u
  let d := fun n => Ds n - G
  refine strong_from_tests (w := v) (G := d) hΩ ?_ (ENNReal.add_ne_top.mpr ⟨hC, hA⟩) ?_ ?_ ?_
  · intro n
    filter_upwards [(hw n).witness, hu.witness] with t ht ht'
    exact sub_witness ht ht'
  · intro n
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (eLpNorm_sub_le (f := Function.uncurry (w n)) (g := Function.uncurry u)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add (hw n).value hu.value)
  · intro n i
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (eLpNorm_sub_le (f := Function.uncurry (Ds n (Pi.single i 1)))
      (g := Function.uncurry (G (Pi.single i 1))) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (add_le_add ((hw n).partials i) (hu.partials i))
  · intro φ hφ
    have hm : MemLp φ 2 σ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
    refine (hp φ hφ).congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
    filter_upwards [(hw n).witness, hu.witness] with t ht ht'
    simp only [v, Pi.sub_apply, sub_mul]
    rw [integral_sub (f := fun x => w n t x * φ x) (g := fun x => u t x * φ x)
      (ht.1.integrable_mul hm) (ht'.1.integrable_mul hm)]

/-- On a bounded three-dimensional domain with `C³` boundary and a positive time interval,
convergence against bounded cylinder tests strengthens to cylinder `L²` convergence if the
sequence has a uniform `L²(H^(k+1))` bound, the limit belongs to that space, and the sequence
has weak time derivatives with common initial datum and a uniform `L^s` dual norm bound for
`1 < s < ∞`. The spatial exponent in the dual test space is arbitrary. -/
public theorem FieldLimit.strong (h : FieldLimit τ σ w u) (hT : 0 < T)
    (hΩ : IsBoundedC3Domain Ω) (hs : 1 < s) (htop : s ≠ ⊤) (hC : C ≠ ⊤)
    (hw : ∀ n, IsWeakTimeDerivDual ℓ s Ω T (w n) u₀ (d n))
    (hb : ∀ n, eLpNorm (fun t => dualNorm ℓ Ω fun f _ => d n t f) s τ ≤ C)
    (hD : ∀ n, IsBochnerSobolev (k + 1) 2 2 Ω T (w n) (Ds n))
    (hB : ∀ n, bochnerSobolevNorm (k + 1) 2 2 Ω T (Ds n) ≤ C)
    (hu : IsBochnerSobolev (k + 1) 2 2 Ω T u G) :
    Tendsto (fun n => eLpNorm (Function.uncurry (w n) - Function.uncurry u) 2 Q) atTop (𝓝 0) := by
  refine strong_difference (Ds := Ds) hΩ hC hu.2.2.2.ne
    (fun n => first_bound hΩ (hD n) (hB n)) (first_bound hΩ hu le_rfl) ?_
  exact fun φ hφ => h.strong_pair hT hΩ hs htop hC hw hb (smooth_witness Ω ℓ hφ.1 hφ.2.1)
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1)

/-- Under convergence against bounded cylinder tests on a bounded three-dimensional `C³`
domain and a positive time interval, each first spatial derivative converges strongly in
cylinder `L²` if the sequence is uniformly bounded in `L²(H^(k+2))`, the limit belongs to that
space, and the weak time derivatives have common initial datum and a uniform `L^s` dual norm
bound with `1 < s < ∞` at any spatial test exponent. -/
public theorem FieldLimit.strong_partial (h : FieldLimit τ σ w u) (hT : 0 < T)
    (hΩ : IsBoundedC3Domain Ω) (hs : 1 < s) (htop : s ≠ ⊤) (hC : C ≠ ⊤)
    (hw : ∀ n, IsWeakTimeDerivDual ℓ s Ω T (w n) u₀ (d n))
    (hb : ∀ n, eLpNorm (fun t => dualNorm ℓ Ω fun f _ => d n t f) s τ ≤ C)
    (hD : ∀ n, IsBochnerSobolev (k + 2) 2 2 Ω T (w n) (Ds n))
    (hB : ∀ n, bochnerSobolevNorm (k + 2) 2 2 Ω T (Ds n) ≤ C)
    (hu : IsBochnerSobolev (k + 2) 2 2 Ω T u G) (i : Fin 3) :
    Tendsto (fun n => eLpNorm (Function.uncurry (Ds n (Pi.single i 1)) -
      Function.uncurry (G (Pi.single i 1))) 2 Q) atTop (𝓝 0) := by
  refine strong_difference (w := fun n => Ds n (Pi.single i 1))
    (Ds := fun n m => Ds n (m + Pi.single i 1)) hΩ hC hu.2.2.2.ne
    (fun n => first_bound_partial hΩ i (hD n) (hB n)) (first_bound_partial hΩ i hu le_rfl) ?_
  intro φ hφ
  have hs' : ContDiff ℝ ∞ (partialDeriv i φ) :=
    (hφ.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hc' : HasCompactSupport (partialDeriv i φ) := hφ.2.1.fderiv_apply ℝ _
  have hp := h.strong_pair hT hΩ hs htop hC hw hb (smooth_witness Ω ℓ hs' hc')
    (hs'.continuous.memLp_of_hasCompactSupport hc')
  have he {v : Field3} {P : Idx → Field3} (hv : IsBochnerSobolev (k + 2) 2 2 Ω T v P) :
      ∀ᵐ t ∂τ, (∫ x in Ω, v t x * partialDeriv i φ x) =
        -∫ x in Ω, P (Pi.single i 1) t x * φ x := by
    filter_upwards [hv.2.2.1] with t ht
    simpa [mixedDeriv_single] using (ht.2 (Pi.single i 1) (by simp)).2.2.2 φ hφ
  refine hp.congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
  filter_upwards [he (hD n), he hu] with t hn ht
  rw [hn, ht]
  ring

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

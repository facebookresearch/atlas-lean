/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.LogFace
public import Domains.Biology.CyclicDiffusionCriterion.TimeTest
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Exit estimates on population faces

Stop at the first zero of a compactly supported function equal to one throughout the starting
box. The generator bound controls the probability of an early hit. This also supplies compact
localizations reaching any fixed horizon as the boxes grow.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted.Face

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open MathlibExt.Probability.Diffusion
open scoped NNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}

/-- Active log coordinates as a function of the population state. -/
@[expose] public def chart (S : Finset (Fin 3)) (x : State) : S → ℝ := logs S (coordinates x)

/-- The chart is Borel measurable, including on states with missing species. -/
public theorem measurable_chart (S : Finset (Fin 3)) : Measurable (chart S) := by
  apply Measurable.of_eval
  intro i
  exact ((continuous_apply i.val).comp closed_coordinates.continuous).measurable.log

/-- The chart is continuous on the relative interior of the face. -/
public theorem continuous_chart (S : Finset (Fin 3)) : ContinuousOn (chart S) (states S) := by
  exact (smooth_logs S).continuousOn.comp closed_coordinates.continuous.continuousOn
    (fun _ hx => mem_region hx)

/-- The states on the exact face with active log coordinates in the closed box of radius `R`. -/
@[expose] public def box (S : Finset (Fin 3)) (R : ℝ) : Set State :=
  point S '' closedBall 0 R

/-- The face box is compact as the image of a closed ball under the inverse chart. -/
public theorem compact_box (S : Finset (Fin 3)) (R : ℝ) : IsCompact (box S R) := by
  exact (isCompact_closedBall _ _).image (lip_point S).continuous

/-- Box membership means having the prescribed support and bounded active log coordinates. -/
public theorem mem_box {x : State} {R : ℝ} :
    x ∈ box S R ↔ x ∈ states S ∧ ‖chart S x‖ ≤ R := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨point_mem S z, by simpa [chart, logs_point, mem_closedBall] using hz⟩
  · rintro ⟨hx, h⟩
    exact ⟨chart S x, by simpa [mem_closedBall] using h, point_logs hx⟩

/-- A diffusion started on an exact face stays on that face at all times almost surely. -/
public theorem paths (hp : IsKolmogorovDiffusion d P) {x : State} (hx : x ∈ states S) :
    ∀ᵐ ω ∂P x, ∀ t, ω t ∈ states S := by
  filter_upwards [hp.faces x] with ω hω
  intro t i
  rw [← hx i, pos_iff_ne_zero, pos_iff_ne_zero]
  exact not_congr (hω t i)

private theorem cutoff (S : Finset (Fin 3)) (R : ℝ) :
    ∃ χ : Ambient → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ (∀ z, χ z ≤ 1) ∧
      (∀ x ∈ box S R, χ (coordinates x) = 1) ∧
      (∀ x ∈ states S, coordinates x ∈ tsupport χ → x ∈ box S (R + 1)) := by
  let U := region S ∩ logs S ⁻¹' ball 0 (R + 1)
  have hu : IsOpen U := (smooth_logs S).continuousOn.isOpen_inter_preimage (open_region S)
    isOpen_ball
  have hk := (compact_box S R).image closed_coordinates.continuous
  have hku : coordinates '' box S R ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h, h'⟩ := mem_box.mp hx
    refine ⟨mem_region h, ?_⟩
    rw [mem_preimage, mem_ball, dist_zero_right]
    exact h'.trans_lt (lt_add_one R)
  obtain ⟨V, hv, hkv, hvu, hc⟩ := exists_open_between_and_isCompact_closure hk hu hku
  obtain ⟨χ, hχ, h, hs, h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2) hv hk.isClosed hkv
  have ht : tsupport χ = closure V := congrArg closure hs
  have hχ' : IsCompact (tsupport χ) := ht.symm ▸ hc
  refine ⟨χ, hχ, hχ', fun z => (h ⟨z, rfl⟩).2,
    fun x hx => (h₁ _).mp ⟨x, hx, rfl⟩, ?_⟩
  intro x hx hz
  rw [ht] at hz
  have hx' := (hvu hz).2
  rw [mem_preimage, mem_ball, dist_zero_right] at hx'
  exact mem_box.mpr ⟨hx, hx'.le⟩

private theorem before_zero {X : ℝ≥0 → ℝ} (h₀ : X 0 = 1)
    {τ : ℝ≥0} (hp : ∀ t < τ, X t ≠ 0) : ∀ t ≤ τ, t ∈ closure (Function.support X) := by
  intro t ht
  by_cases h : 0 = τ
  · have h' : t = 0 := le_antisymm (ht.trans h.ge) bot_le
    exact subset_closure (show X t ≠ 0 by rw [h', h₀]; exact one_ne_zero)
  · have e : Ico 0 τ ⊆ Function.support X := fun z hz => hp z hz.2
    apply closure_mono e
    rw [closure_Ico h]
    exact ⟨bot_le, ht⟩

private theorem zero_before_cap {X : ℝ≥0 → Trajectory → ℝ} {T : ℝ≥0} {ω : Trajectory}
    (hc : Continuous (X · ω)) (h : hittingBtwn X {0} 0 T ω < T) :
    X (hittingBtwn X {0} 0 T ω) ω = 0 := by
  have hs : IsCompact (Icc (0 : ℝ≥0) T ∩ (X · ω) ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  simp only [hittingBtwn_def] at h ⊢
  split at h
  · rename_i he
    rw [ite_eq_left he]
    obtain ⟨s, h₁, h₂⟩ := he
    exact (hs.sInf_mem ⟨s, h₁, h₂⟩).2
  · exact (lt_irrefl _ h).elim

private theorem exit_cost (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    {x : State} {T : ℝ≥0} {χ : Ambient → ℝ} (hc : ContDiff ℝ 2 χ)
    (hχ : ∀ z, χ z ≤ 1) (h₀ : χ (coordinates x) = 1)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ z, ‖generator d χ z‖ ≤ B)
    {τ : Trajectory → ℝ≥0} (hτ : IsStoppingTime trajectoryFiltration
      fun ω => (τ ω : WithTop ℝ≥0)) (ht : ∀ ω, τ ω ≤ T)
    (hz : ∀ ω, τ ω < T → χ (coordinates (ω (τ ω))) = 0)
    {K : Set State} (hk : IsCompact K) (hw : ∀ᵐ ω ∂P x, ∀ t ≤ τ ω, ω t ∈ K) :
    (P x).real {ω | τ ω < T} ≤ B * T := by
  have := hp.probability
  have h := stopped_moments hd hp (hk.image closed_coordinates.continuous) isOpen_univ
    (subset_univ _) hc.contDiffOn hτ ht
    (hw.mono fun ω hω t ht' => mem_image_of_mem _ (hω t ht'))
  let M := fun ω => fluctuation d χ (τ ω) ω
  have hi : Integrable M (P x) := h.1
  have he : (∫ ω, M ω ∂P x) = 0 := h.2.1
  let E := {ω | τ ω < T}
  have hm : MeasurableSet E := by
    have h' := (trajectoryFiltration.le T) _ (hτ.measurableSet_lt T)
    simpa only [E, WithTop.coe_lt_coe] using h'
  have hb (ω) : -(B * (T : ℝ)) ≤ ∫ r in (0 : ℝ)..(τ ω : ℝ), generator d χ (ω r.toNNReal) := by
    apply (abs_le.mp _).1
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => hg (ω r.toNNReal))).trans ?_
    rw [sub_zero, abs_of_nonneg (τ ω).coe_nonneg]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ht ω)) hB
  have hle : ∀ᵐ ω ∂P x, E.indicator (fun _ => (1 : ℝ)) ω ≤ B * T - M ω := by
    filter_upwards [hp.initial x] with ω hω
    simp only [M, fluctuation, hω, h₀]
    by_cases e : ω ∈ E
    · rw [indicator_of_mem e, hz ω e]
      linarith [hb ω]
    · rw [indicator_of_notMem e]
      linarith [hb ω, hχ (coordinates (ω (τ ω)))]
  have q : Integrable (fun ω => B * (T : ℝ) - M ω) (P x) := (integrable_const _).sub hi
  have e := integral_mono_ae ((integrable_const _).indicator hm) q hle
  rw [integral_indicator_const 1 hm, smul_eq_mul, mul_one, integral_sub (integrable_const _) hi,
    he, integral_const, probReal_univ, one_smul, sub_zero] at e
  exact e

/-- For a Kolmogorov diffusion satisfying the standing assumptions, uniformly over starts
in the face box of radius `R` and horizons `T`, there is a stopping time at most `T` through
which paths almost surely stay inside the box of radius `R + 1`. The stopping time equals `T`
if the path stays in the initial box through `T`. The probability of stopping early is at most
`B T` for a common `B ≥ 0`. -/
public theorem stop_box (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (S : Finset (Fin 3)) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ≥0, ∃ τ : Trajectory → ℝ≥0,
      (IsStoppingTime trajectoryFiltration fun ω => (τ ω : WithTop ℝ≥0)) ∧
      (∀ ω, τ ω ≤ T) ∧ (∀ ω, (∀ t ≤ T, ω t ∈ box S R) → τ ω = T) ∧
      ∀ x ∈ box S R, (∀ᵐ ω ∂P x, ∀ t ≤ τ ω, ω t ∈ box S (R + 1)) ∧
        (P x).real {ω | τ ω < T} ≤ B * T := by
  obtain ⟨χ, hc, hs, hχ, h₁, h₂⟩ := cutoff S R
  obtain ⟨B, hg⟩ := (generator_continuous hd hc).bounded_above_of_compact_support
    (generator_support d hs)
  have hB := (norm_nonneg _).trans (hg 0)
  refine ⟨B, hB, ?_⟩
  intro T
  let X (t : ℝ≥0) (ω : Trajectory) := χ (coordinates (ω t))
  let τ := hittingBtwn X {0} 0 T
  have ca := hc.continuous.comp closed_coordinates.continuous
  have c (ω : Trajectory) : Continuous (X · ω) := ca.comp ω.continuous
  have hτ := Stopped.stop_zero (X := X) (ℱ := trajectoryFiltration)
    (fun t => ca.measurable.comp (adapted_eval t)) c T
  have ht (ω) : τ ω ≤ T := hittingBtwn_le ω
  have hz (ω) (h : τ ω < T) : X (τ ω) ω = 0 := zero_before_cap (c ω) h
  refine ⟨τ, hτ, ht, ?_, ?_⟩
  · intro ω hw
    by_contra he
    have h := hz ω (lt_of_le_of_ne (ht ω) he)
    exact zero_ne_one (h.symm.trans (h₁ _ (hw _ (ht ω))))
  intro x hx
  have hw : ∀ᵐ ω ∂P x, ∀ t ≤ τ ω, ω t ∈ box S (R + 1) := by
    filter_upwards [hp.initial x, paths hp (mem_box.mp hx).1] with ω hω hface
    intro t ht'
    refine h₂ _ (hface t) ?_
    have h₀ : X 0 ω = 1 := by simp only [X, hω, h₁ x hx]
    have hne (r) (hr : r < τ ω) : X r ω ≠ 0 :=
      fun he => notMem_of_lt_hittingBtwn hr bot_le he
    have hcl := before_zero h₀ hne t ht'
    have hsub : Function.support (X · ω) ⊆ (coordinates ∘ ω) ⁻¹' tsupport χ :=
      fun _ h => subset_tsupport χ h
    exact closure_minimal hsub ((isClosed_tsupport χ).preimage
      (closed_coordinates.continuous.comp ω.continuous)) hcl
  exact ⟨hw, exit_cost hd hp hc hχ (h₁ x hx) hB hg hτ ht hz (compact_box _ _) hw⟩

end WantedExt.Biology.StochasticRockPaperScissorsWanted.Face

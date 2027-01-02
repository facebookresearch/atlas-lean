/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.PathTransfer
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Moments

/-!
# Finite-dimensional expectations and the initial state

A bounded continuous multiplier of a finite history can be combined with any one further
continuous test by indexing the combined vector by `Option`. The empty history suffices
for the initial moment estimates.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → ProbabilityMeasure (Ω k)}
    {X : (k : ℕ) → ℝ → Ω k → State} {μ : ProbabilityMeasure CPath}

/-- Convergence of expectations of every continuous test on finitely many states at fixed
nonnegative times to its expectation under the path law `μ`. -/
@[expose] public def FiniteLimit (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (X : (k : ℕ) → ℝ → Ω k → State) (μ : ProbabilityMeasure CPath) : Prop :=
  ∀ (ι : Type) [Finite ι] (τ : ι → ℝ≥0) (F : (ι → State) → ℝ), Continuous F →
    Tendsto (fun k => ∫ ω, F (fun i => X k (τ i) ω) ∂(P k : Measure (Ω k))) atTop
      (𝓝 (∫ p, F (fun i => p (τ i)) ∂(μ : Measure CPath)))

/-- A grid limit with a measurable realization agreeing almost surely at every sampled
time yields convergence of all finite-dimensional continuous test expectations. -/
public theorem GridLimit.finiteLimit {Q : ProbabilityMeasure Samples} {R : Samples → CPath}
    (h : GridLimit P X Q) (hR : Measurable R)
    (hr : ∀ᵐ x ∂(Q : Measure Samples), ∀ i, R x (sampleTime i).toNNReal = x i) :
    FiniteLimit P X (Q.map R) := by
  intro ι _ τ F hf
  let G : C(ι → State, ℝ) := ⟨F, hf⟩
  have ht := (ProbabilityMeasure.continuous_integral_continuousMap G).continuousAt.tendsto.comp
    (h.finite_laws hR hr τ)
  have hm (k) : Measurable (fun ω i => X k (τ i) ω) :=
    Measurable.of_eval fun i => h.measurable k _
  have hm' : Measurable (fun (p : CPath) i => p (τ i)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  simp only [Function.comp_def, ProbabilityMeasure.toMeasure_map, G, ContinuousMap.coe_mk,
    integral_map (hm _).aemeasurable hf.aestronglyMeasurable,
    integral_map hm'.aemeasurable hf.aestronglyMeasurable] at ht
  exact ht

/-- Multiply a continuous observation at any nonnegative time by a continuous test of
finitely many other nonnegative times under convergence of finite-dimensional expectations. -/
public theorem FiniteLimit.weighted (h : FiniteLimit P X μ) {ι : Type} [Finite ι]
    (τ : ι → ℝ≥0) (W : C(ι → State, ℝ)) {F : State → ℝ} (hf : Continuous F) (t : ℝ≥0) :
    Tendsto (fun k => ∫ ω, W (fun i => X k (τ i) ω) * F (X k t ω) ∂(P k : Measure (Ω k)))
      atTop (𝓝 (∫ p, W (fun i => p (τ i)) * F (p t) ∂(μ : Measure CPath))) := by
  let times : Option ι → ℝ≥0 := fun i => Option.elim i t τ
  exact h (Option ι) times (fun x => W (fun i => x (some i)) * F (x none))
    ((W.continuous.comp (continuous_pi fun i => continuous_apply (some i))).mul
      (hf.comp (continuous_apply none)))

variable {m n : ℕ → ℕ+} {w σ ρ : ℝ}
    (e : (k : ℕ) → Evolution (m k) (n k) w σ ρ (P k : Measure (Ω k)))
    {ν : ℕ → State} {ν₀ : State}
    (h : FiniteLimit P (fun k t ω => empirical (m k) (n k) ((e k).X t ω)) μ)
    (hm : Tendsto (fun k => (m k : ℕ)) atTop atTop) (hν : Tendsto ν atTop (𝓝 ν₀))
    (hi : ∀ k, iIndepFun (fun i ω => position (n k) ((e k).X 0 ω i)) (P k : Measure (Ω k)))
    (hl : ∀ k i, HasLaw (fun ω => position (n k) ((e k).X 0 ω i)) (ν k).toMeasure
      (P k : Measure (Ω k)))

include h hm hν hi hl

private lemma initial_moment (a : ℕ) : ∀ᵐ p ∂(μ : Measure CPath),
    pairing (fun z => z ^ (a + 1)) (p 0) = pairing (fun z => z ^ (a + 1)) ν₀ := by
  let f := fun z : ℝ => z ^ (a + 1)
  let M := pairing f
  let G := fun x => (M x - M ν₀) ^ 2
  have hc : Continuous M := continuous_pairing (by unfold f; fun_prop)
  have hg : Continuous G := (hc.sub continuous_const).pow _
  have ht : Tendsto (fun k => ∫ ω, G (empirical (m k) (n k) ((e k).X 0 ω)) ∂(P k : Measure (Ω k)))
      atTop (𝓝 (∫ p, G (p 0) ∂(μ : Measure CPath))) := by
    simpa only [NNReal.coe_zero] using h Unit (fun _ => 0) (fun v => G (v ()))
      (hg.comp (continuous_apply ()))
  have hi' : Tendsto (fun k => (m k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hlim : Tendsto (fun k => 2 * (m k : ℝ)⁻¹ + 2 * (M (ν k) - M ν₀) ^ 2) atTop (𝓝 0) := by
    simpa using (hi'.const_mul 2).add ((((hc.tendsto _).comp hν).sub_const (M ν₀)).pow 2
      |>.const_mul 2)
  have hle : (∫ p, G (p 0) ∂(μ : Measure CPath)) ≤ 0 := by
    refine le_of_tendsto_of_tendsto ht hlim (Eventually.of_forall fun k => ?_)
    let A := fun x : Configuration (m k) (n k) => (obs f x - M (ν k)) ^ 2
    have hA := integrable_config (P := (P k : Measure (Ω k))) ((e k).measurable_at 0) A
    have hG := integrable_config (P := (P k : Measure (Ω k))) ((e k).measurable_at 0)
      (fun x => G (empirical (m k) (n k) x))
    refine (integral_mono hG
      ((hA.const_mul 2).fun_add (integrable_const (2 * (M (ν k) - M ν₀) ^ 2)))
      (fun ω => ?_)).trans ?_
    · dsimp only [G, A, M, obs]
      linarith only [sq_nonneg (pairing f (empirical (m k) (n k) ((e k).X 0 ω)) +
        pairing f ν₀ - 2 * pairing f (ν k))]
    · rw [integral_add (hA.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (initial_mse _ _ (hi k) (hl k) a) zero_le_two) le_rfl
  have hiG : Integrable (fun p : CPath => G (p 0)) (μ : Measure CPath) := by
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound
      (hg.measurable.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      K (Eventually.of_forall fun p => hK _ (mem_univ _))
  have hpos : 0 ≤ (fun p : CPath => G (p 0)) := fun p => sq_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg hpos hiG).mp (le_antisymm hle (integral_nonneg hpos))
  filter_upwards [hz] with p hp
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)

/-- Under finite-dimensional convergence of the empirical measures, if group counts grow
to infinity and initial group positions are independent with common laws tending to `ν₀`,
the path law starts at `ν₀` almost surely. -/
public theorem initial_state : ∀ᵐ p ∂(μ : Measure CPath), p 0 = ν₀ := by
  have hall := ae_all_iff.mpr (initial_moment e h hm hν hi hl)
  exact hall.mono fun _ hh => state_ext hh

end Domains.Biology.PopulationGenetics.TwoScaleSelection

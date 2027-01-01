/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Model
public import MathlibExt.Probability.Diffusion.Stopped
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Localization of the Kolmogorov martingale problem

Cutting off in the ambient space permits the use of logarithmic tests on a face without
changing the generator or the squared fluctuation rate before the exit time.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.Diffusion
open scoped NNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {φ : Ambient → ℝ}

/-- `Isometry.isClosedEmbedding` for the coordinate inclusion into the ambient space. -/
public theorem closed_coordinates : IsClosedEmbedding coordinates := by
  exact Isometry.isClosedEmbedding fun _ _ => rfl

/-- By `Filtration.stronglyAdapted_natural`, each time evaluation is measurable with
respect to the trajectory filtration at that time. -/
public theorem adapted_eval : Adapted trajectoryFiltration (fun t (ω : Trajectory) => ω t) := by
  exact fun t => (Filtration.stronglyAdapted_natural (u := fun t (ω : Trajectory) => ω t)
    (fun s => (continuous_eval_const s).measurable.stronglyMeasurable) t).measurable

private theorem partial_smooth (hf : ContDiff ℝ 2 φ) (i : Fin 3) :
    ContDiff ℝ 1 (fun x => fderiv ℝ φ x (Pi.single i 1)) := by
  exact (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

/-- Under the standing assumptions the generator of a twice continuously differentiable
ambient test is continuous on the orthant. -/
public theorem generator_continuous (hd : StandingAssumptions d) (hf : ContDiff ℝ 2 φ) :
    Continuous (generator d φ) := by
  have h := closed_coordinates.continuous
  have h₁ (i : Fin 3) := (partial_smooth hf i).continuous
  have h₂ (i : Fin 3) := (partial_smooth hf i).continuous_fderiv (by decide)
  have f (i : Fin 3) := (hd.drift_lipschitz i).continuous
  have g (i : Fin 3) := (hd.noise_lipschitz i).continuous
  unfold generator
  fun_prop

/-- The generator of a compactly supported ambient test is compactly supported on the orthant. -/
public theorem generator_support (d : KolmogorovData) (hs : HasCompactSupport φ) :
    HasCompactSupport (generator d φ) := by
  refine HasCompactSupport.intro (closed_coordinates.isCompact_preimage hs) fun x hx => ?_
  change coordinates x ∉ tsupport φ at hx
  have h (i : Fin 3) : fderiv ℝ (fun z => fderiv ℝ φ z (Pi.single i 1)) (coordinates x) = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun hi => hx (tsupport_fderiv_apply_subset ℝ _ hi))
  simp [generator, h, fderiv_of_notMem_tsupport ℝ hx]

/-- The covariance form of the diffusion acting on the gradient of an ambient test. -/
@[expose] public def varianceRate (d : KolmogorovData) (φ : Ambient → ℝ) (x : State) : ℝ :=
  ∑ i, ∑ j, (x i : ℝ) * (x j : ℝ) * d.g i x * d.g j x * covariance d i j *
    fderiv ℝ φ (coordinates x) (Pi.single i 1) * fderiv ℝ φ (coordinates x) (Pi.single j 1)

/-- For a twice continuously differentiable ambient test the generator of its square minus
twice the test times its generator is the covariance form of its gradient. -/
public theorem generator_square (d : KolmogorovData) (hf : ContDiff ℝ 2 φ) (x : State) :
    generator d (fun z => φ z ^ 2) x - 2 * φ (coordinates x) * generator d φ x =
      varianceRate d φ x := by
  have h (z : Ambient) (i : Fin 3) :
      fderiv ℝ (fun w => φ w ^ 2) z (Pi.single i 1) =
        2 * φ z * fderiv ℝ φ z (Pi.single i 1) := by
    rw [fderiv_fun_pow 2 (hf.differentiable (by decide) z)]
    simp [two_smul, two_mul]
  let v := coordinates x
  have j (i j : Fin 3) :
      fderiv ℝ (fun z => 2 * φ z * fderiv ℝ φ z (Pi.single i 1)) v (Pi.single j 1) =
        2 * φ v * fderiv ℝ (fun z => fderiv ℝ φ z (Pi.single i 1)) v (Pi.single j 1) +
        2 * fderiv ℝ φ v (Pi.single i 1) * fderiv ℝ φ v (Pi.single j 1) := by
    have hφ := hf.differentiable (by decide) v
    rw [fderiv_fun_mul (hφ.const_mul 2) ((partial_smooth hf i).differentiable_one v),
      fderiv_const_mul hφ]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  unfold v at j
  unfold generator varianceRate
  simp only [h, j]
  rw [mul_add, add_sub_add_comm]
  have hd : (∑ i, (x i : ℝ) * d.f i x *
      (2 * φ (coordinates x) * fderiv ℝ φ (coordinates x) (Pi.single i 1))) -
      2 * φ (coordinates x) * ∑ i, (x i : ℝ) * d.f i x *
        fderiv ℝ φ (coordinates x) (Pi.single i 1) = 0 := by
    rw [sub_eq_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd, zero_add]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A function twice continuously differentiable on an open neighborhood of a compact
ambient set agrees near that compact set with a compactly supported global `C²` function. -/
public theorem local_test {K U : Set Ambient} (hk : IsCompact K) (hu : IsOpen U) (hku : K ⊆ U)
    (hf : ContDiffOn ℝ 2 φ U) : ∃ ψ : Ambient → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
      ∀ x ∈ K, ψ =ᶠ[𝓝 x] φ := by
  obtain ⟨V, hv, hkv, hvu, hc⟩ := exists_open_between_and_isCompact_closure hk hu hku
  obtain ⟨L, hl, hkl, hlv⟩ := exists_compact_between hk hv hkv
  obtain ⟨χ, hχ, _, hs, ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2) hv hl.isClosed hlv
  have hz (x : Ambient) (hx : x ∉ closure V) : χ x = 0 := by
    by_contra h
    exact hx (subset_closure (hs ▸ (show x ∈ Function.support χ from h)))
  refine ⟨fun x => χ x * φ x, contDiff_iff_contDiffAt.mpr fun x => ?_,
    HasCompactSupport.intro hc (fun x hx => by simp [hz x hx]), ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hu.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show x ∈ (closure V)ᶜ from fun h => hx (hvu h))] with y hy
      simp [hz y hy]
  · intro x hx
    filter_upwards [mem_interior_iff_mem_nhds.mp (hkl hx)] with y hy
    simp [(ho y).mp hy]

private def ofCompact (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hf : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) (x : State) :
    Stopped.Test trajectoryFiltration (P x) where
  X t ω := φ (coordinates (ω t))
  a t ω := generator d φ (ω t)
  b t ω := generator d (fun z => φ z ^ 2) (ω t)
  cx ω := hf.continuous.comp (closed_coordinates.continuous.comp ω.continuous)
  ca ω := (generator_continuous hd hf).comp ω.continuous
  cb ω := (generator_continuous hd (hf.pow 2)).comp ω.continuous
  ad t := (generator_continuous hd hf).measurable.comp (adapted_eval t)
  bd := by
    obtain ⟨A, hA⟩ := hf.continuous.bounded_above_of_compact_support hs
    obtain ⟨B, hB⟩ := (generator_continuous hd hf).bounded_above_of_compact_support
      (generator_support d hs)
    exact ⟨max 0 (max A B), le_max_left _ _, fun _ _ =>
      ⟨(hA _).trans (le_max_of_le_right (le_max_left _ _)),
       (hB _).trans (le_max_of_le_right (le_max_right _ _))⟩⟩
  mt := hp.martingale x φ hf hs
  sq := hp.martingale x _ (hf.pow 2) (by
    simp only [pow_two]
    exact hs.mul_right (f' := φ))

/-- The increment of an ambient test along a trajectory after subtracting its integrated
Kolmogorov generator. -/
@[expose] public def fluctuation (d : KolmogorovData) (φ : Ambient → ℝ) (t : ℝ≥0)
    (ω : Trajectory) : ℝ := φ (coordinates (ω t)) - φ (coordinates (ω 0)) -
      ∫ r in (0 : ℝ)..(t : ℝ), generator d φ (ω r.toNNReal)

/-- Under the standing assumptions and diffusion hypotheses, let `τ` be a stopping time
bounded by `T`. Suppose the coordinates stay almost surely in a compact subset of an open
set through `τ` and `φ` is `C²` on that open set. Then the stopped fluctuation is integrable
with mean zero, and its square and integrated variance rate are integrable with equal means. -/
public theorem stopped_moments (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    {K U : Set Ambient} (hk : IsCompact K) (hu : IsOpen U) (hku : K ⊆ U)
    (hf : ContDiffOn ℝ 2 φ U) {x : State} {τ : Trajectory → ℝ≥0} {T : ℝ≥0}
    (hτ : IsStoppingTime trajectoryFiltration fun ω => (τ ω : WithTop ℝ≥0))
    (ht : ∀ ω, τ ω ≤ T) (hx : ∀ᵐ ω ∂P x, ∀ t ≤ τ ω, coordinates (ω t) ∈ K) :
    let M := fun ω => fluctuation d φ (τ ω) ω
    let V := fun ω => ∫ r in (0 : ℝ)..(τ ω : ℝ), varianceRate d φ (ω r.toNNReal)
    Integrable M (P x) ∧ (∫ ω, M ω ∂P x) = 0 ∧ Integrable (fun ω => M ω ^ 2) (P x) ∧
      Integrable V (P x) ∧ (∫ ω, M ω ^ 2 ∂P x) = ∫ ω, V ω ∂P x := by
  intro M V
  have := hp.probability
  obtain ⟨ψ, hψ, hs, he⟩ := local_test hk hu hku hf
  let p := ofCompact hd hp hψ hs x
  have h₁ := Stopped.mean_zero (M := p.increment) p.mt p.continuous_increment
    (by simp [Stopped.Test.increment]) hτ ht
  have h₂ := p.second_moment hτ ht (x := ψ (coordinates x)) (by
    filter_upwards [hp.initial x] with ω hω
    change ψ (coordinates (ω 0)) = _
    rw [hω])
  have hloc (ω : Trajectory) (hω : ∀ t ≤ τ ω, coordinates (ω t) ∈ K)
      (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) (τ ω : ℝ)) :
      ψ =ᶠ[𝓝 (coordinates (ω r.toNNReal))] φ := by
    rw [uIcc_of_le (τ ω).coe_nonneg] at hr
    apply he _ (hω _ _)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
    exact hr.2
  have e₁ : (fun ω => p.increment (τ ω) ω) =ᵐ[P x] M := by
    filter_upwards [hx] with ω hω
    change fluctuation d ψ (τ ω) ω = fluctuation d φ (τ ω) ω
    rw [fluctuation, fluctuation, (he _ (hω _ le_rfl)).eq_of_nhds,
      (he _ (hω 0 bot_le)).eq_of_nhds]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    have h := hloc ω hω r hr
    have hj (v : Ambient) : fderiv ℝ (fun z => fderiv ℝ ψ z v) (coordinates (ω r.toNNReal)) =
        fderiv ℝ (fun z => fderiv ℝ φ z v) (coordinates (ω r.toNNReal)) := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
      rw [hz]
    simp only [generator, hj, h.fderiv_eq (𝕜 := ℝ)]
  have e₂ : (fun ω => ∫ r in (0 : ℝ)..(τ ω : ℝ), p.bracket r.toNNReal ω) =ᵐ[P x] V := by
    filter_upwards [hx] with ω hω
    refine intervalIntegral.integral_congr fun r hr => ?_
    change generator d (fun z => ψ z ^ 2) (ω r.toNNReal) -
      2 * ψ (coordinates (ω r.toNNReal)) * generator d ψ (ω r.toNNReal) = _
    rw [generator_square d hψ]
    simp only [varianceRate, (hloc ω hω r hr).fderiv_eq (𝕜 := ℝ)]
  have e₃ : (fun ω => p.increment (τ ω) ω ^ 2) =ᵐ[P x] fun ω => M ω ^ 2 :=
    e₁.mono fun _ h => congrArg (· ^ 2) h
  exact ⟨h₁.1.congr e₁, (integral_congr_ae e₁).symm.trans h₁.2, h₂.1.congr e₃, h₂.2.1.congr e₂,
    (integral_congr_ae e₃).symm.trans (h₂.2.2.trans (integral_congr_ae e₂))⟩

end WantedExt.Biology.StochasticRockPaperScissorsWanted

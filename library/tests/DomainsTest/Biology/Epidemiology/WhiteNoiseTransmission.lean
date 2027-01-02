/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.WhiteNoiseTransmission
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.ItoIntegralProperties

/-!
# Tests for the white-noise transmission model

* The drift and the diffusion are evaluated at a state with four different positive coordinates,
  and the diffusion is shown not to be globally Lipschitz.
* The theorem is applied to an actual Brownian motion with its natural filtration, to an infected
  initial state, and to parameters of both signs.
* Local solutions whose lifetime is an explosion time are unique.
* Without infection and virus the model is deterministic. Its explicit solution is a local solution
  with infinite lifetime, so the maximal solution never explodes and has the same paths.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open WantedExt.Biology.WhiteNoiseTransmissionWanted

public section

namespace DomainsTest.Biology.Epidemiology.WhiteNoiseTransmission

/-! ### The coefficients -/

/-- At `(s, i, r, w) = (2, 3, 4, 7)` the incidence is `(1 * 3 + 2 * 7) * 2 = 34`. -/
example : drift 11 1 2 3 4 5 6 7 ![2, 3, 4, 7] = ![-29, -2, 3, -31] := by
  ext j
  fin_cases j <;> norm_num [drift]

/-- The noise moves mass from susceptible to infected and leaves the other coordinates alone. -/
example : diffusion 1 2 ![2, 3, 4, 7] = ![-34, 34, 0, 0] := by
  ext j
  fin_cases j <;> norm_num [diffusion]

/-- The diffusion is not globally Lipschitz, so the theorem needs a localization. -/
example (K : ℝ≥0) : ¬ LipschitzWith K (diffusion 1 1) := by
  intro h
  have h1 := h.dist_le_mul ![(K : ℝ) + 1, K + 1, 0, 0] 0
  have h2 : dist (![(K : ℝ) + 1, K + 1, 0, 0] : State) 0 ≤ K + 1 := by
    refine (dist_pi_le_iff (by positivity)).2 fun j ↦ ?_
    have hK : (0 : ℝ) ≤ K + 1 := by positivity
    fin_cases j <;> simp [abs_of_nonneg hK, hK]
  have h3 := dist_le_pi_dist (diffusion 1 1 ![(K : ℝ) + 1, K + 1, 0, 0]) (diffusion 1 1 0) 1
  have h4 : dist (diffusion 1 1 ![(K : ℝ) + 1, K + 1, 0, 0] 1) (diffusion 1 1 0 1) =
      (K + 1) * (K + 1) := by
    simp [diffusion, abs_mul_abs_self]
  have h5 : (K : ℝ) * dist (![(K : ℝ) + 1, K + 1, 0, 0] : State) 0 ≤ K * (K + 1) :=
    mul_le_mul_of_nonneg_left h2 K.coe_nonneg
  have h6 : (0 : ℝ) ≤ K := K.coe_nonneg
  nlinarith

/-! ### An actual Brownian motion -/

/-- The hypotheses on the driving noise hold for some Brownian motion with its natural filtration,
and the epidemic started with infected individuals and virus then has a maximal solution. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 ‹_›)
    (B : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → State) (τ : Ω → WithTop ℝ≥0),
    IsBrownianReal B P ∧
      IsLocalSolution P F B (drift 2 3 5 1 2 1 4 6) (diffusion 1 2) ![5, 1, 0, 2] X τ ∧
      IsExplosionTime P X τ := by
  obtain ⟨μ, hμ⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hBm, -, -, hB⟩ :=
    hμ.exists_isBrownianReal_modification fun t ↦ measurable_pi_apply t
  obtain ⟨X, τ, h1, h2, -⟩ := (whiteNoiseTransmission_existsUnique μ _ B hB
    (adapted_natural_of_measurable hBm) (hB.toIsPreBrownianReal.indep_natural hBm)
    2 3 5 1 2 1 4 6 1 2 one_pos two_pos).2.2 ![5, 1, 0, 2] fun j ↦ by
      fin_cases j <;> norm_num
  exact ⟨_, _, μ, _, B, X, τ, hB, h1, h2⟩

section Driver

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- Parameters other than the noise intensities may be negative. -/
example (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P) :
    ∃ X τ, IsLocalSolution P F B (drift (-1) (-2) 3 (-4) 5 (-6) 7 (-8)) (diffusion 1 1)
      ![1, 2, 3, 4] X τ ∧ IsExplosionTime P X τ := by
  obtain ⟨X, τ, h1, h2, -⟩ := (whiteNoiseTransmission_existsUnique P F B hB hBF hBindep
    (-1) (-2) 3 (-4) 5 (-6) 7 (-8) 1 1 one_pos one_pos).2.2 ![1, 2, 3, 4] fun j ↦ by
      fin_cases j <;> norm_num
  exact ⟨X, τ, h1, h2⟩

/-! ### Uniqueness of exploding solutions -/

/-- Two local solutions whose lifetimes are explosion times have the same lifetime and the same
paths. -/
theorem unique_of_isExplosionTime (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {recruitment β₁ β₂ d d₁ σ α η η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) {x₀ : State}
    (hx₀ : ∀ j, 0 ≤ x₀ j) {Y Z : ℝ≥0 → Ω → State} {υ ζ : Ω → WithTop ℝ≥0}
    (hY : IsLocalSolution P F B (drift recruitment β₁ β₂ d d₁ σ α η) (diffusion η₁ η₂) x₀ Y υ)
    (hZ : IsLocalSolution P F B (drift recruitment β₁ β₂ d d₁ σ α η) (diffusion η₁ η₂) x₀ Z ζ)
    (hYe : IsExplosionTime P Y υ) (hZe : IsExplosionTime P Z ζ) :
    ∀ᵐ ω ∂P, υ ω = ζ ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < υ ω → Y t ω = Z t ω := by
  obtain ⟨X, τ, hX, -, hmax⟩ := (whiteNoiseTransmission_existsUnique P F B hB hBF hBindep
    recruitment β₁ β₂ d d₁ σ α η η₁ η₂ hη₁ hη₂).2.2 x₀ hx₀
  -- an exploding local solution lives as long as the maximal one
  have key : ∀ {V : ℝ≥0 → Ω → State} {ξ : Ω → WithTop ℝ≥0},
      IsLocalSolution P F B (drift recruitment β₁ β₂ d d₁ σ α η) (diffusion η₁ η₂) x₀ V ξ →
      IsExplosionTime P V ξ →
      ∀ᵐ ω ∂P, ξ ω = τ ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → X t ω = V t ω := by
    intro V ξ hV hVe
    filter_upwards [hmax V ξ hV, hX.2.1, hV.2.1, hVe] with ω h1 h2 h3 h4
    have he : ξ ω = τ ω := by
      refine h1.1.eq_of_not_lt fun hlt ↦ ?_
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
      have hT0 : 0 < T := (WithTop.coe_pos (a := T)).1 (hT ▸ h3.1)
      have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
      have h5 : Tendsto (fun t ↦ ‖X t ω‖) (𝓝[<] T) atTop :=
        (h4 T hT.symm).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have h6 : (t : WithTop ℝ≥0) < ξ ω := hT ▸ WithTop.coe_lt_coe.2 ht
          rw [h1.2 t (lt_min (h6.trans hlt) h6)])
      have hTτ : (T : WithTop ℝ≥0) < τ ω := hT.trans_lt hlt
      have h7 : ContinuousWithinAt (fun t ↦ X t ω) (Set.Iio T) T :=
        (h2.2.2 T hTτ).mono fun t ht ↦ by
          have h8 : (t : WithTop ℝ≥0) < T := WithTop.coe_lt_coe.2 ht
          exact h8.trans hTτ
      exact not_tendsto_nhds_of_tendsto_atTop h5 _ h7.norm
    refine ⟨he, fun t ht ↦ h1.2 t (lt_min ht (he ▸ ht))⟩
  filter_upwards [key hY hYe, key hZ hZe] with ω h1 h2
  exact ⟨h1.1.trans h2.1.symm, fun t ht ↦
    (h1.2 t (h1.1 ▸ ht)).symm.trans (h2.2 t (h1.1 ▸ ht))⟩

/-! ### The disease-free solution -/

/-- The solution of `s' = 2 - s`, `s 0 = 3`, without infected individuals and virus. -/
noncomputable def diseaseFree (t : ℝ≥0) (_ : Ω) : State := ![2 + Real.exp (-t), 0, 0, 0]

private theorem continuous_diseaseFree (ω : Ω) : Continuous fun t ↦ diseaseFree t ω := by
  refine continuous_pi fun j ↦ ?_
  fin_cases j
  · change Continuous fun t : ℝ≥0 ↦ 2 + Real.exp (-t)
    fun_prop
  all_goals exact continuous_const

private theorem stoppedDiffusion_diseaseFree (η₁ η₂ : ℝ) (θ : Ω → ℝ≥0) (j : Fin 4) :
    stoppedDiffusion (diffusion η₁ η₂) diseaseFree θ j = 0 := by
  ext t ω
  fin_cases j <;> simp [stoppedDiffusion, diffusion, diseaseFree]

private theorem integral_drift_diseaseFree (β₁ β₂ d₁ σ α η : ℝ) (T : ℝ≥0) (ω : Ω) (j : Fin 4) :
    diseaseFree T ω j = (![3, 0, 0, 0] : State) j +
      ∫ u in (0 : ℝ)..T, drift 2 β₁ β₂ 1 d₁ σ α η (diseaseFree u.toNNReal ω) j := by
  have h : ∫ u in (0 : ℝ)..T, (2 - (2 + Real.exp (-u.toNNReal))) = Real.exp (-T) - 1 := by
    have h1 : ∫ u in (0 : ℝ)..T, (2 - (2 + Real.exp (-u.toNNReal))) =
        ∫ u in (0 : ℝ)..T, -Real.exp (-u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le T.coe_nonneg] at hu
      simp [Real.coe_toNNReal _ hu.1]
    rw [h1, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg fun u ↦ Real.exp u,
      integral_exp]
    simp
  fin_cases j
  · simp only [diseaseFree, drift]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero, zero_mul, sub_zero, one_mul]
    rw [h]
    ring
  all_goals simp [diseaseFree, drift]

/-- The disease-free path is a local solution with infinite lifetime. -/
theorem isLocalSolution_diseaseFree (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    (β₁ β₂ d₁ σ α η η₁ η₂ : ℝ) :
    IsLocalSolution P F B (drift 2 β₁ β₂ 1 d₁ σ α η) (diffusion η₁ η₂) ![3, 0, 0, 0]
      diseaseFree fun _ ↦ ⊤ := by
  have hp : IsProgressive F (diseaseFree (Ω := Ω)) := fun T ↦
    (continuous_diseaseFree (Ω := Unit) ()).measurable.comp
      (measurable_subtype_coe.comp measurable_fst)
  have hz : IsProgressive F (0 : ℝ≥0 → Ω → ℝ) := fun T ↦ measurable_const
  have hstop : ∀ (θ : ℝ≥0) (t : ℝ≥0) (ω : Ω),
      stoppedProcess diseaseFree (fun _ ↦ (θ : WithTop ℝ≥0)) t ω = diseaseFree (min t θ) ω :=
    fun θ t ω ↦ by
      change diseaseFree (min (t : WithTop ℝ≥0) θ).untopA ω = _
      rw [← WithTop.coe_min]
      rfl
  refine ⟨fun i ↦ by simp, ae_of_all _ fun ω ↦ ⟨WithTop.coe_lt_top 0, ?_,
    (continuous_diseaseFree ω).continuousOn⟩, fun n _ ↦ n, fun n ↦ isStoppingTime_const F _,
    ae_of_all _ fun ω ↦ ⟨fun m n h ↦ Nat.cast_le.2 h, fun n ↦ WithTop.coe_lt_top _, ?_⟩,
    fun n ↦ ⟨?_, ae_of_all _ fun ω ↦ ?_, fun j t ↦ ?_⟩⟩
  · ext j
    fin_cases j <;> norm_num [diseaseFree]
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ absurd ha not_top_lt⟩
    obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.1 ha.ne_top
    obtain ⟨k, hk⟩ := exists_nat_gt c
    filter_upwards [eventually_ge_atTop k] with n hn
    exact WithTop.coe_lt_coe.2 (hk.trans_le (Nat.cast_le.2 hn))
  · exact (hp.isStronglyProgressive.stoppedProcess (isStoppingTime_const F _)).isProgressive
  · simp only [hstop]
    exact (continuous_diseaseFree ω).comp (continuous_id.min continuous_const)
  · rw [stoppedDiffusion_diseaseFree]
    have h0 : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t,
        ‖(0 : ℝ≥0 → Ω → ℝ) u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by simp
    refine ⟨isItoApproximable_of_isProgressive hz t h0, h0, ?_⟩
    filter_upwards [itoIntegral_smul hB hBF hBindep hz 0 t h0] with ω hω
    rw [smul_zero, zero_mul] at hω
    have hc : Continuous fun u : ℝ ↦
        drift 2 β₁ β₂ 1 d₁ σ α η (diseaseFree u.toNNReal ω) j := by
      have h1 := (whiteNoiseTransmission_existsUnique P F B hB hBF hBindep
        2 β₁ β₂ 1 d₁ σ α η 1 1 one_pos one_pos).1.continuous
      exact (continuous_apply j).comp
        (h1.comp ((continuous_diseaseFree ω).comp continuous_real_toNNReal))
    refine ⟨hc.intervalIntegrable _ _, ?_⟩
    rw [hω, add_zero, ← NNReal.coe_min]
    exact integral_drift_diseaseFree β₁ β₂ d₁ σ α η _ ω j

/-- A maximal solution started without infection and virus never explodes, and it is the
disease-free path. -/
example (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    (β₁ β₂ d₁ σ α η : ℝ) {X : ℝ≥0 → Ω → State} {τ : Ω → WithTop ℝ≥0}
    (hX : IsLocalSolution P F B (drift 2 β₁ β₂ 1 d₁ σ α η) (diffusion 1 2) ![3, 0, 0, 0] X τ)
    (hXe : IsExplosionTime P X τ) :
    ∀ᵐ ω ∂P, τ ω = ⊤ ∧ ∀ t : ℝ≥0, X t ω = ![2 + Real.exp (-t), 0, 0, 0] := by
  have hx₀ : ∀ j, 0 ≤ (![3, 0, 0, 0] : State) j := fun j ↦ by fin_cases j <;> norm_num
  filter_upwards [unique_of_isExplosionTime hB hBF hBindep one_pos two_pos hx₀ hX
    (isLocalSolution_diseaseFree hB hBF hBindep β₁ β₂ d₁ σ α η 1 2) hXe
    (ae_of_all _ fun _ T hT ↦ absurd hT WithTop.top_ne_coe)] with ω hω
  exact ⟨hω.1, fun t ↦ hω.2 t (hω.1 ▸ WithTop.coe_lt_top t)⟩

end Driver

end DomainsTest.Biology.Epidemiology.WhiteNoiseTransmission

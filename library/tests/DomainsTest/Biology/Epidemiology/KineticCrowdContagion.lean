/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.KineticCrowdContagion
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Tests for the kinetic crowd model with disease-state transitions.

* Directions and unit vectors for `Nθ = 2, 3, 4`.
* Moments of a distribution `f₁` on two directions and two disease states whose four entries
  differ and depend on time and position (density `34` and class density `19` at time `2` and
  position `(3, 5)`), and the population and a compartment total of a distribution `f₂` on the
  box `[0, 2] × [0, 3]`.
* The velocity, the flux, the total flux and the three interaction terms of a model `M₁` whose
  speed depends on the density field, the time and the position, with asymmetric turning
  probabilities, density-dependent rates `μ(ρ) = ρ + 1`, `η(ρ) = 2ρ`, and a kernel whose
  direction factor depends on the partner's direction and whose disease factor encodes
  contagion of a susceptible walker by an infectious one.
* The product kernel at one entry, condition (2) for a model `M₂` with that product kernel, and
  its failure when only the turning probabilities or only the kernel are not normalized.
* Classical solutions: a travelling linear profile (transport only), an exponential relaxation
  driven by turning, an exponential relaxation driven by encounters, a profile that solves the
  equation on the domain `{0}` but not on `{(1, 0)}`, and a profile that solves it for times in
  `(0, 2)` but not in `(0, 3)`; and two non-solutions that satisfy every balance equation with
  Lean's junk derivative `0` at one point but are not differentiable there, once in time and once
  in space.
* The predicate constrains only times strictly between `0` and `T` and points of the domain:
  transport whose speed is `0` only for times in `(0, 1)`, a profile whose fluxes are not
  differentiable off the domain `{(0, 1)}`, a scaled jump that is constant in time on the domain
  `{0}`, and relaxation by turning on the open half-plane `x₀ > 0`, whose boundary has no turning,
  are solutions; the jump is no solution on the domain `{0}` either.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Topology
open MathlibExt.Probability.FokkerPlanck (divergence)

namespace DomainsTest.Biology.Epidemiology.KineticCrowdContagion

open Domains.Biology.Epidemiology.KineticCrowdContagion

/-! ### Directions -/

example : direction 3 2 = 4 * π / 3 := by
  simp [direction]
  ring

theorem direction_two_zero : direction 2 0 = 0 := by simp [direction]

theorem direction_two_one : direction 2 1 = π := by
  simp [direction]

theorem unitVector_two_zero : unitVector 2 0 = ![1, 0] := by
  simp [unitVector, direction_two_zero]

theorem unitVector_two_one : unitVector 2 1 = ![-1, 0] := by
  simp [unitVector, direction_two_one]

example : unitVector 4 1 = ![0, 1] := by
  have h : direction 4 1 = π / 2 := by
    simp [direction]
    ring
  simp [unitVector, h]

/-! ### Moments -/

/-- Entries `i + 2j + 1 + t x₀`. -/
noncomputable def f₁ : Distribution 2 (Fin 2) := fun i j t x =>
  ((i : ℕ) : ℝ) + 2 * ((j : ℕ) : ℝ) + 1 + t * x 0

/-- The test position `(3, 5)`. -/
def p₁ : Fin 2 → ℝ := ![3, 5]

theorem density_f₁ : density f₁ 2 p₁ = 34 := by
  simp [density, f₁, p₁, Fin.sum_univ_two]
  norm_num

example : classDensity f₁ 1 2 p₁ = 19 := by
  simp [classDensity, f₁, p₁, Fin.sum_univ_two]
  norm_num

/-- Entries `(i + 2j + 1)(1 + t)`, constant in space. -/
noncomputable def f₂ : Distribution 2 (Fin 2) := fun i j t _ =>
  (((i : ℕ) : ℝ) + 2 * ((j : ℕ) : ℝ) + 1) * (1 + t)

/-- The box `[0, 2] × [0, 3]`, of area `6`. -/
def box : Set (Fin 2 → ℝ) := Icc 0 ![2, 3]

theorem volume_box : volume.real box = 6 := by
  rw [box, measureReal_def, Real.volume_Icc_pi_toReal (by
    intro c; fin_cases c <;> simp)]
  simp [Fin.prod_univ_two]
  norm_num

example : population box f₂ 1 = 120 := by
  simp only [population, density, f₂, Fin.sum_univ_two]
  rw [setIntegral_const, volume_box]
  norm_num

example : compartmentTotal box f₂ 1 1 = 84 := by
  simp only [compartmentTotal, classDensity, f₂, Fin.sum_univ_two]
  rw [setIntegral_const, volume_box]
  norm_num

/-! ### Velocity, fluxes and interactions -/

/-- Turning probabilities whose rows sum to `1` (`isNormalized_M₂`) and whose first column
sums to `11/12`. -/
noncomputable def turnA : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun _ h i =>
  ![![1 / 4, 3 / 4], ![2 / 3, 1 / 3]] h i

example : ∑ h, turnA 0 h 0 = 11 / 12 := by
  simp [turnA, Fin.sum_univ_two]
  norm_num

/-- Direction factor: turn to the partner's direction with probability `3/5`. -/
noncomputable def B₁ : (ℝ → (Fin 2 → ℝ) → ℝ) → ℝ → (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun _ _ _ _ k i => if i = k then 3 / 5 else 2 / 5

/-- Disease factor: a susceptible walker (`0`) meeting an infectious one (`1`) becomes
infectious with probability `1/2`; every other state is kept. -/
noncomputable def B₂ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s r j =>
  if s = 0 ∧ r = 1 then 1 / 2 else if j = s then 1 else 0

/-- A model whose speed depends on the density field, the time and the position. -/
noncomputable def M₁ : Model 2 (Fin 2) where
  speed ρ t x := ρ t x + t * x 1
  envRate ρ := ρ + 1
  encounterRate ρ := 2 * ρ
  turn := turnA
  kernel ρ t x h k s r i j := ρ t x * (B₁ ρ t x h k i * B₂ s r j)

example : M₁.velocity (fun t x => t + x 0) 1 2 p₁ = ![-15, 0] := by
  simp only [Model.velocity, M₁, unitVector_two_one, p₁]
  ext c
  fin_cases c <;> norm_num

example : flux M₁ f₁ 1 1 2 p₁ = ![-440, 0] := by
  simp only [flux, Model.velocity, M₁, density_f₁, unitVector_two_one]
  ext c
  fin_cases c <;> norm_num [f₁, p₁]

example : totalFlux M₁ f₁ 2 p₁ = ![-88, 0] := by
  simp only [totalFlux, flux, Model.velocity, M₁, density_f₁, Fin.sum_univ_two,
    unitVector_two_zero, unitVector_two_one]
  ext c
  fin_cases c <;> norm_num [f₁, p₁]

theorem envTerm_M₁ : envTerm M₁ f₁ 0 1 2 p₁ = -35 / 12 := by
  simp only [envTerm, M₁, density_f₁, Fin.sum_univ_two, turnA]
  simp [f₁, p₁]
  norm_num

theorem encounterTerm_M₁ : encounterTerm M₁ f₁ 0 1 2 p₁ = 4400892 / 5 := by
  simp only [encounterTerm, M₁, density_f₁, Fin.sum_univ_two, B₁, B₂]
  simp [f₁, p₁]
  norm_num

example : interaction M₁ f₁ 0 1 2 p₁ = -35 / 12 + 4400892 / 5 := by
  rw [interaction, envTerm_M₁, encounterTerm_M₁]

/-! ### Condition (2) -/

example : productKernel B₁ B₂ (fun _ _ => 0) 0 p₁ 0 1 0 1 1 1 = 3 / 10 := by
  simp [productKernel, B₁, B₂]
  norm_num

/-- `M₁` with the product kernel of `B₁` and `B₂`. -/
noncomputable def M₂ : Model 2 (Fin 2) := { M₁ with kernel := productKernel B₁ B₂ }

theorem isNormalized_M₂ : M₂.IsNormalized where
  turn_sum x h := by
    fin_cases h <;> simp [M₂, M₁, turnA, Fin.sum_univ_two] <;> norm_num
  kernel_sum ρ t x h k s r := by
    fin_cases h <;> fin_cases k <;> fin_cases s <;> fin_cases r <;>
      simp [M₂, productKernel, B₁, B₂, Fin.sum_univ_two] <;> norm_num

example : ¬ ({ M₂ with turn := fun _ _ _ => 1 / 4 } : Model 2 (Fin 2)).IsNormalized := by
  intro h
  have := h.turn_sum 0 0
  norm_num at this

example :
    ¬ ({ M₂ with kernel := fun _ _ _ _ _ _ _ _ _ => 1 / 8 } : Model 2 (Fin 2)).IsNormalized := by
  intro h
  have := h.kernel_sum (fun _ _ => 0) 0 0 0 0 0 0
  norm_num at this

/-! ### Classical solutions -/

/-- Transport only, at constant speed `v`, with one disease state. -/
noncomputable def transportModel (v : ℝ) : Model 2 (Fin 1) where
  speed _ _ _ := v
  envRate _ := 0
  encounterRate _ := 0
  turn _ _ _ := 0
  kernel _ _ _ _ _ _ _ _ _ := 0

theorem interaction_transportModel (v : ℝ) (f : Distribution 2 (Fin 1)) (i : Fin 2) (j : Fin 1)
    (t : ℝ) (x : Fin 2 → ℝ) : interaction (transportModel v) f i j t x = 0 := by
  simp [interaction, envTerm, encounterTerm, transportModel]

/-- The linear profile `x₀ - 3t cos θᵢ` travelling at speed `3` along each direction. -/
noncomputable def wave : Distribution 2 (Fin 1) := fun i _ t x => x 0 - 3 * t * cos (direction 2 i)

/-- The time derivative `-3 cos θᵢ` cancels the divergence `3 cos θᵢ`; the interactions
vanish. -/
theorem isSolution_wave : IsSolution (transportModel 3) univ 1 wave where
  differentiableAt_time t _ x _ i j := by
    unfold wave
    fun_prop
  differentiableAt_flux t _ x _ i j := by
    rw [flux_eq]
    exact (by unfold wave transportModel; fun_prop :
      DifferentiableAt ℝ (fun y => wave i j t y * (transportModel 3).speed (density wave) t y)
        x).smul_const _
  balance t _ x _ i j := by
    have hd : HasDerivAt (fun s => wave i j s x) (-(3 * 1 * cos (direction 2 i))) t :=
      (((hasDerivAt_id t).const_mul 3).mul_const _).const_sub _
    have e : (fun y => wave i j t y * (transportModel 3).speed (density wave) t y) =
        fun y => (y 0 - 3 * t * cos (direction 2 i)) * 3 := rfl
    have hf : HasFDerivAt (fun y : Fin 2 → ℝ => (y 0 - 3 * t * cos (direction 2 i)) * 3)
        ((3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x := by
      have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
        hasFDerivAt_apply 0 x
      exact (h0.sub_const (3 * t * cos (direction 2 i))).mul_const (3 : ℝ)
    rw [divergence_flux _ _ _ _ _ (e ▸ hf.differentiableAt), e, hf.fderiv, hd.deriv,
      interaction_transportModel]
    simp [unitVector]

/-- Uniform turning probabilities `1/2` at rate `1`, with one disease state and speed `0`. -/
noncomputable def turningModel : Model 2 (Fin 1) where
  speed _ _ _ := 0
  envRate _ := 1
  encounterRate _ := 0
  turn _ _ _ := 1 / 2
  kernel _ _ _ _ _ _ _ _ _ := 0

/-- `1 + e^{-t}` and `1 - e^{-t}` in the two directions. -/
noncomputable def relax : Distribution 2 (Fin 1) := fun i _ t _ =>
  1 + (1 - 2 * ((i : ℕ) : ℝ)) * exp (-t)

/-- The time derivative `∓e^{-t}` equals the interaction with the environment. -/
theorem isSolution_relax : IsSolution turningModel univ 1 relax where
  differentiableAt_time t _ x _ i j := by
    unfold relax
    fun_prop
  differentiableAt_flux t _ x _ i j := by
    rw [flux_eq]
    exact (by unfold relax turningModel; fun_prop :
      DifferentiableAt ℝ (fun y => relax i j t y * turningModel.speed (density relax) t y)
        x).smul_const _
  balance t _ x _ i j := by
    have e : (fun y => relax i j t y * turningModel.speed (density relax) t y) = fun _ => 0 := by
      funext y
      simp [turningModel]
    have hd : HasDerivAt (fun s => relax i j s x)
        ((1 - 2 * ((i : ℕ) : ℝ)) * (exp (-t) * (-1))) t :=
      (((hasDerivAt_neg t).exp).const_mul _).const_add 1
    rw [divergence_flux _ _ _ _ _ (e ▸ differentiableAt_const _), e, hd.deriv]
    fin_cases i <;>
      simp [interaction, envTerm, encounterTerm, turningModel, relax, Fin.sum_univ_two] <;> ring

/-- Encounters at rate `η(ρ) = ρ` with the product kernel of a uniform direction factor and a
disease factor that keeps every state; speed `0`. -/
noncomputable def encounterModel : Model 2 (Fin 2) where
  speed _ _ _ := 0
  envRate _ := 0
  encounterRate ρ := ρ
  turn _ _ _ := 0
  kernel := productKernel (fun _ _ _ _ _ _ => 1 / 2) fun s _ j => if j = s then 1 else 0

/-- `1/4 ± c_j e^{-t}` with `c₀ = 1/8`, `c₁ = 3/16`. -/
noncomputable def mix : Distribution 2 (Fin 2) := fun i j t _ =>
  1 / 4 + (1 - 2 * ((i : ℕ) : ℝ)) * ((((j : ℕ) : ℝ) + 2) / 16) * exp (-t)

example (t : ℝ) (x : Fin 2 → ℝ) : density mix t x = 1 := by
  simp [density, mix, Fin.sum_univ_two]
  ring

/-- The time derivative equals the interaction between walkers. -/
theorem isSolution_mix : IsSolution encounterModel univ 1 mix where
  differentiableAt_time t _ x _ i j := by
    unfold mix
    fun_prop
  differentiableAt_flux t _ x _ i j := by
    rw [flux_eq]
    exact (by unfold mix encounterModel; fun_prop :
      DifferentiableAt ℝ (fun y => mix i j t y * encounterModel.speed (density mix) t y)
        x).smul_const _
  balance t _ x _ i j := by
    have e : (fun y => mix i j t y * encounterModel.speed (density mix) t y) = fun _ => 0 := by
      funext y
      simp [encounterModel]
    have hd : HasDerivAt (fun s => mix i j s x)
        ((1 - 2 * ((i : ℕ) : ℝ)) * ((((j : ℕ) : ℝ) + 2) / 16) * (exp (-t) * (-1))) t :=
      (((hasDerivAt_neg t).exp).const_mul _).const_add _
    rw [divergence_flux _ _ _ _ _ (e ▸ differentiableAt_const _), e, hd.deriv]
    fin_cases i <;> fin_cases j <;>
      simp [interaction, envTerm, encounterTerm, encounterModel, productKernel, mix, density,
        Fin.sum_univ_two] <;> ring

/-- `x₀²`, to be transported at speed `1`. -/
noncomputable def bowl : Distribution 2 (Fin 1) := fun _ _ _ x => x 0 * x 0

/-- A solution on the domain `{0}`. -/
theorem isSolution_bowl : IsSolution (transportModel 1) {0} 1 bowl where
  differentiableAt_time t _ x _ i j := differentiableAt_const _
  differentiableAt_flux t _ x _ i j := by
    rw [flux_eq]
    exact (by unfold bowl transportModel; fun_prop :
      DifferentiableAt ℝ (fun y => bowl i j t y * (transportModel 1).speed (density bowl) t y)
        x).smul_const _
  balance t _ x hx i j := by
    obtain rfl := hx
    have e : (fun y => bowl i j t y * (transportModel 1).speed (density bowl) t y) =
        fun y => y 0 * y 0 := by
      funext y
      simp [bowl, transportModel]
    have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) 0 :=
      hasFDerivAt_apply 0 0
    have hf := h0.fun_mul h0
    rw [divergence_flux _ _ _ _ _ (e ▸ hf.differentiableAt), e, hf.fderiv,
      interaction_transportModel]
    simp [bowl]


/-- No solution on the domain `{(1, 0)}`: there the divergence is `2`. -/
example : ¬ IsSolution (transportModel 1) {![1, 0]} 1 bowl := by
  intro h
  have hb := h.balance (1 / 2) ⟨by norm_num, by norm_num⟩ ![1, 0] rfl 0 0
  have e : (fun y => bowl 0 0 (1 / 2) y * (transportModel 1).speed (density bowl) (1 / 2) y) =
      fun y => y 0 * y 0 := by
    funext y
    simp [bowl, transportModel]
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) ![1, 0] :=
    hasFDerivAt_apply 0 _
  have hf := h0.fun_mul h0
  rw [divergence_flux _ _ _ _ _ (e ▸ hf.differentiableAt), e, hf.fderiv,
    interaction_transportModel, show (fun s => bowl 0 0 s ![1, 0]) = fun _ => (1 : ℝ) * 1 from
      by funext s; simp [bowl], deriv_const, unitVector_two_zero] at hb
  norm_num at hb

/-- `|t| + |t - 2|`, equal to `2` on `(0, 2)`. -/
noncomputable def tent : Distribution 2 (Fin 1) := fun _ _ t _ => |t| + |t - 2|

theorem hasDerivAt_tent {t : ℝ} (ht : t ∈ Ioo 0 2) (i : Fin 2) (j : Fin 1) (x : Fin 2 → ℝ) :
    HasDerivAt (fun s => tent i j s x) 0 t := by
  refine (hasDerivAt_const t (2 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  simp only [tent, abs_of_pos hs.1, abs_of_neg (sub_neg.2 hs.2)]
  ring

/-- A solution for times in `(0, 2)` only. -/
theorem isSolution_tent : IsSolution (transportModel 0) univ 2 tent where
  differentiableAt_time t ht x _ i j := (hasDerivAt_tent ht i j x).differentiableAt
  differentiableAt_flux t _ x _ i j := by
    rw [flux_eq]
    exact (by simp [transportModel] :
      DifferentiableAt ℝ (fun y => tent i j t y * (transportModel 0).speed (density tent) t y)
        x).smul_const _
  balance t ht x _ i j := by
    have e : (fun y => tent i j t y * (transportModel 0).speed (density tent) t y) =
        fun _ => 0 := by
      funext y
      simp [transportModel]
    rw [divergence_flux _ _ _ _ _ (e ▸ differentiableAt_const _), e,
      (hasDerivAt_tent ht i j x).deriv, interaction_transportModel]
    simp


/-- No solution for times in `(0, 3)`: at `t = 5/2` the time derivative is `2`. -/
example : ¬ IsSolution (transportModel 0) univ 3 tent := by
  intro h
  have hb := h.balance (5 / 2) ⟨by norm_num, by norm_num⟩ 0 trivial 0 0
  have hd : HasDerivAt (fun s => tent 0 0 s 0) (2 * 1) (5 / 2) := by
    refine (((hasDerivAt_id (5 / 2 : ℝ)).const_mul 2).sub_const 2).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < 5 / 2 by norm_num)] with s (hs : 2 < s)
    simp only [tent, abs_of_pos (show 0 < s by linarith), abs_of_pos (sub_pos.2 hs), id]
    ring
  have e : (fun y => tent 0 0 (5 / 2) y * (transportModel 0).speed (density tent) (5 / 2) y) =
      fun _ => 0 := by
    funext y
    simp [transportModel]
  rw [divergence_flux _ _ _ _ _ (e ▸ differentiableAt_const _), e, hd.deriv,
    interaction_transportModel] at hb
  norm_num at hb

/-- A unit jump at time `1`. -/
noncomputable def jump : Distribution 2 (Fin 1) := fun _ _ t _ => if t < 1 then 0 else 1

theorem not_differentiableAt_jump :
    ¬ DifferentiableAt ℝ (fun s : ℝ => if s < 1 then (0 : ℝ) else 1) 1 := by
  intro hd
  have hc := hd.continuousAt
  have h1 : Tendsto (fun s : ℝ => if s < 1 then (0 : ℝ) else 1) (𝓝[<] 1) (𝓝 1) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ => if s < 1 then (0 : ℝ) else 1) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
    simp [hs]
  exact one_ne_zero (tendsto_nhds_unique h1 h2)

/-- With the junk derivative `0` at time `1`, the jump satisfies every balance equation. -/
theorem balance_jump (t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) (j : Fin 1) :
    deriv (fun s => jump i j s x) t + divergence (flux (transportModel 0) jump i j t) x =
      interaction (transportModel 0) jump i j t x := by
  have hz : deriv (fun s => jump i j s x) t = 0 := by
    rcases lt_trichotomy t 1 with h | rfl | h
    · refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [Iio_mem_nhds h] with s (hs : s < 1)
      simp [jump, hs]
    · exact deriv_zero_of_not_differentiableAt (by simpa [jump] using not_differentiableAt_jump)
    · refine ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioi_mem_nhds h] with s (hs : 1 < s)
      simp [jump, not_lt.2 hs.le]
  have e : (fun y => jump i j t y * (transportModel 0).speed (density jump) t y) =
      fun _ => 0 := by
    funext y
    simp [transportModel]
  rw [divergence_flux _ _ _ _ _ (e ▸ differentiableAt_const _), e, hz,
    interaction_transportModel]
  simp

/-- The jump is not differentiable at time `1`, so it is no solution. -/
example : ¬ IsSolution (transportModel 0) univ 2 jump := fun h =>
  not_differentiableAt_jump (by
    simpa [jump] using h.differentiableAt_time 1 ⟨one_pos, one_lt_two⟩ 0 trivial 0 0)

/-- `|x₀|` with speed `1`. -/
noncomputable def vee : Distribution 2 (Fin 1) := fun _ _ _ x => |x 0|

theorem not_differentiableAt_vee (c : ℝ) (hc : c ≠ 0) :
    ¬ DifferentiableAt ℝ (fun y : Fin 2 → ℝ => |y 0| * c) 0 := by
  intro h0
  have hl : DifferentiableAt ℝ (fun s : ℝ => (Pi.single 0 s : Fin 2 → ℝ)) 0 :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0).differentiableAt
  have hz : (Pi.single 0 (0 : ℝ) : Fin 2 → ℝ) = 0 := Pi.single_zero _
  have hcomp := ((hz ▸ h0).comp (0 : ℝ) hl).mul_const c⁻¹
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def, hc] using hcomp)

/-- At the origin the fluxes `±|x₀| (1, 0)` have the junk divergence `0`, so `vee` satisfies the
balance equations there. -/
theorem balance_vee (t : ℝ) (i : Fin 2) (j : Fin 1) :
    deriv (fun s => vee i j s 0) t + divergence (flux (transportModel 1) vee i j t) 0 =
      interaction (transportModel 1) vee i j t 0 := by
  rw [interaction_transportModel, show (fun s => vee i j s 0) = fun _ => |(0 : Fin 2 → ℝ) 0|
    from rfl, deriv_const, zero_add]
  simp only [MathlibExt.Probability.FokkerPlanck.divergence,
    MathlibExt.Probability.FokkerPlanck.pderiv, Fin.sum_univ_two]
  have hc : cos (direction 2 i) ≠ 0 := by
    fin_cases i <;> simp [direction_two_zero, direction_two_one]
  have hs : sin (direction 2 i) = 0 := by
    fin_cases i <;> simp [direction_two_zero, direction_two_one]
  have e0 : (fun y => flux (transportModel 1) vee i j t y 0) =
      fun y : Fin 2 → ℝ => |y 0| * cos (direction 2 i) := by
    funext y
    simp [flux, Model.velocity, transportModel, vee, unitVector]
  have e1 : (fun y => flux (transportModel 1) vee i j t y 1) = fun _ : Fin 2 → ℝ => (0 : ℝ) := by
    funext y
    simp [flux, Model.velocity, transportModel, vee, unitVector, hs]
  rw [e0, e1, fderiv_zero_of_not_differentiableAt (not_differentiableAt_vee _ hc)]
  simp

/-- The flux `|x₀| (1, 0)` is not differentiable at the origin, so `vee` is no solution on
`{0}`. -/
example : ¬ IsSolution (transportModel 1) {0} 1 vee := by
  intro h
  have hd := h.differentiableAt_flux (1 / 2) ⟨by norm_num, by norm_num⟩ 0 rfl 0 0
  rw [flux_eq, unitVector_two_zero] at hd
  exact not_differentiableAt_vee 1 one_ne_zero
    (by simpa [vee, transportModel] using differentiableAt_pi.1 hd 0)

/-! ### Endpoints of the time interval and points outside the domain -/

/-- Transport whose speed is `0` for times in `(0, 1)` and `1` at every other time, with one
disease state. -/
noncomputable def switchModel : Model 2 (Fin 1) where
  speed _ t _ := if 0 < t ∧ t < 1 then 0 else 1
  envRate _ := 0
  encounterRate _ := 0
  turn _ _ _ := 0
  kernel _ _ _ _ _ _ _ _ _ := 0

theorem flux_switchModel {t : ℝ} (ht : t ∈ Ioo 0 1) (i : Fin 2) (j : Fin 1) :
    flux switchModel vee i j t = fun _ => 0 := by
  funext y
  simp [flux, Model.velocity, switchModel, ht.1, ht.2]

/-- `|x₀|` solves the switched transport for times in `(0, 1)`, where the speed is `0`. At the
times `0` and `1` the flux `|x₀| (1, 0)` of the direction `0` is not differentiable at the origin
and has divergence `1` at `(1, 0)`, so the endpoints of the time interval are not part of the
predicate. -/
theorem isSolution_switch : IsSolution switchModel univ 1 vee where
  differentiableAt_time t _ x _ i j := differentiableAt_const _
  differentiableAt_flux t ht x _ i j := by
    rw [flux_switchModel ht]
    exact differentiableAt_const _
  balance t ht x _ i j := by
    have hi : interaction switchModel vee i j t x = 0 := by
      simp [interaction, envTerm, encounterTerm, switchModel]
    rw [flux_switchModel ht, hi, show (fun s => vee i j s x) = fun _ => |x 0| from rfl,
      deriv_const, zero_add]
    simp [MathlibExt.Probability.FokkerPlanck.divergence,
      MathlibExt.Probability.FokkerPlanck.pderiv]

/-- `|x₁|` with speed `1`. -/
noncomputable def ridge : Distribution 2 (Fin 1) := fun _ _ _ x => |x 1|

theorem hasFDerivAt_ridge :
    HasFDerivAt (fun y : Fin 2 → ℝ => |y 1|)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) ![0, 1] := by
  refine (hasFDerivAt_apply 1 _).congr_of_eventuallyEq ?_
  filter_upwards [((continuous_apply 1).isOpen_preimage _ isOpen_Ioi).mem_nhds
    (show (![0, 1] : Fin 2 → ℝ) ∈ (fun y : Fin 2 → ℝ => y 1) ⁻¹' Ioi 0 by simp)] with y hy
  exact abs_of_pos hy

/-- On the domain `{(0, 1)}` the fluxes `|x₁| (cos θᵢ, sin θᵢ) = (±|x₁|, 0)` are differentiable
with divergence `0`, so `ridge` is a solution there although its fluxes are not differentiable at
the origin. -/
theorem isSolution_ridge : IsSolution (transportModel 1) {![0, 1]} 1 ridge where
  differentiableAt_time t _ x _ i j := differentiableAt_const _
  differentiableAt_flux t _ x hx i j := by
    obtain rfl := hx
    rw [flux_eq]
    have e : (fun y => ridge i j t y * (transportModel 1).speed (density ridge) t y) =
        fun y => |y 1| := by
      funext y
      simp [ridge, transportModel]
    exact (e ▸ hasFDerivAt_ridge.differentiableAt).smul_const _
  balance t _ x hx i j := by
    obtain rfl := hx
    have e : (fun y => ridge i j t y * (transportModel 1).speed (density ridge) t y) =
        fun y => |y 1| := by
      funext y
      simp [ridge, transportModel]
    rw [divergence_flux _ _ _ _ _ (e ▸ hasFDerivAt_ridge.differentiableAt), e,
      hasFDerivAt_ridge.fderiv, interaction_transportModel,
      show (fun s => ridge i j s ![0, 1]) = fun _ => |(![0, 1] : Fin 2 → ℝ) 1| from rfl,
      deriv_const]
    fin_cases i <;> simp [unitVector, direction_two_zero, direction_two_one]

/-- A unit jump at time `1` scaled by `x₀`, so constant in time at the origin. -/
noncomputable def scaledJump : Distribution 2 (Fin 1) := fun _ _ t x => if t < 1 then 0 else x 0

/-- On the domain `{0}` the scaled jump is constant in time, so it is a solution there although
its time slice at `(1, 0)` is not differentiable at time `1`. -/
theorem isSolution_scaledJump : IsSolution (transportModel 0) {0} 2 scaledJump where
  differentiableAt_time t _ x hx i j := by
    obtain rfl := hx
    simp [scaledJump]
  differentiableAt_flux t _ x _ i j := by
    rw [flux_eq]
    exact (by simp [transportModel] :
      DifferentiableAt ℝ
        (fun y => scaledJump i j t y * (transportModel 0).speed (density scaledJump) t y)
        x).smul_const _
  balance t _ x hx i j := by
    obtain rfl := hx
    have e : (fun y => scaledJump i j t y * (transportModel 0).speed (density scaledJump) t y) =
        fun _ => 0 := by
      funext y
      simp [transportModel]
    rw [divergence_flux _ _ _ _ _ (e ▸ differentiableAt_const _), e, interaction_transportModel,
      show (fun s => scaledJump i j s 0) = fun _ => (0 : ℝ) by funext s; simp [scaledJump],
      deriv_const]
    simp

/-- The jump is no solution on the domain `{0}` either: its time slice at the origin is not
differentiable at time `1`. -/
example : ¬ IsSolution (transportModel 0) {0} 2 jump := fun h =>
  not_differentiableAt_jump (by
    simpa [jump] using h.differentiableAt_time 1 ⟨one_pos, one_lt_two⟩ 0 rfl 0 0)

/-- Uniform turning probabilities `1/2` at the points with `x₀ > 0` and `0` elsewhere, at rate
`1`, with one disease state and speed `0`. -/
noncomputable def halfPlaneTurningModel : Model 2 (Fin 1) where
  speed _ _ _ := 0
  envRate _ := 1
  encounterRate _ := 0
  turn x _ _ := if 0 < x 0 then 1 / 2 else 0
  kernel _ _ _ _ _ _ _ _ _ := 0

/-- `relax` solves the equation on the open half-plane `x₀ > 0`; on its boundary line `x₀ = 0`
the turning probabilities are `0` and the equation fails. -/
theorem isSolution_relax_halfPlane :
    IsSolution halfPlaneTurningModel {x | 0 < x 0} 1 relax where
  differentiableAt_time t _ x _ i j := by
    unfold relax
    fun_prop
  differentiableAt_flux t _ x _ i j := by
    rw [flux_eq]
    exact (by unfold relax halfPlaneTurningModel; fun_prop :
      DifferentiableAt ℝ
        (fun y => relax i j t y * halfPlaneTurningModel.speed (density relax) t y) x).smul_const _
  balance t _ x hx i j := by
    have e : (fun y => relax i j t y * halfPlaneTurningModel.speed (density relax) t y) =
        fun _ => 0 := by
      funext y
      simp [halfPlaneTurningModel]
    have hd : HasDerivAt (fun s => relax i j s x)
        ((1 - 2 * ((i : ℕ) : ℝ)) * (exp (-t) * (-1))) t :=
      (((hasDerivAt_neg t).exp).const_mul _).const_add 1
    rw [divergence_flux _ _ _ _ _ (e ▸ differentiableAt_const _), e, hd.deriv]
    have hx' : 0 < x 0 := hx
    fin_cases i <;>
      simp [interaction, envTerm, encounterTerm, halfPlaneTurningModel, relax, hx',
        Fin.sum_univ_two] <;> ring

end DomainsTest.Biology.Epidemiology.KineticCrowdContagion

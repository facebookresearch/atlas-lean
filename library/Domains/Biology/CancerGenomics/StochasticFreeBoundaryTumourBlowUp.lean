/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Analysis.ODE.RiccatiLifespan

/-!
# Finite rescaled-time blow-up in the stochastic free-boundary tumour model

In the fixed-ball formulation of the tumour model of Esmaili, Eslahchi and Torres the radius
`η(τ) = R(t)` is a function of the rescaled time `τ = ∫₀ᵗ R(s)⁻² ds`, and it solves
`dη = η u(1, τ) dτ + η dB_*` with the boundary velocity `u(1, τ) = η(τ)² ∫₀¹ ρ² h(ρ, τ) dρ`. If
the volume source `h` is bounded below by a positive constant, the tumour grows at least
exponentially in `t`, so `τ` stays bounded and `η` blows up at a finite rescaled time.

This file makes this precise for one admissible instance of the model: mitosis rate `K_B = 3`,
every other rate `0`, total density `N = 1`, no noise, and only proliferating cells initially
(`p₀ = 1`, `q₀ = a₀ = 0`, `η₀ = 1`). For every control, every pathwise solution of the controlled
state system on `[0, T]` has `T < 1/2`. The proof integrates the proliferating-cell equation
against `ρ² dρ`: integrating the transport term by parts gives the mass balance
`M' = 3 η² M (1 - 3 M)` for `M(τ) = ∫₀¹ ρ² p(ρ, τ) dρ`, so `M ≡ 1/3` by Grönwall's inequality, and
then `η' = η³`, `η(0) = 1`, which leaves `[0, 1/2)`. With the zero control the explicit state
`c = w = p = 1`, `q = a = 0`, `η(τ) = (1 - 2 τ)^{-1/2}` solves the system on every `[0, T]` with
`T < 1/2`, so `1/2` is the maximal horizon. The instance satisfies all the hypotheses of the
source's theorems (`Hypotheses`), so the pathwise state system is not solvable on every horizon
`T > 0`.

## References

* S. Esmaili, M. R. Eslahchi and D. F. M. Torres, "Optimal control for a nonlinear stochastic PDE
  model of cancer growth", *Optimization* 73 (2024), no. 9, 2745–2789,
  <https://doi.org/10.1080/02331934.2023.2232141>; preprint arXiv:2307.09574, whose section and
  equation numbers are used here.
-/

open MeasureTheory Set Real Filter Topology

@[expose] public section

namespace Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumourBlowUp

open Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour

noncomputable section

/-! ## A growing noise-free instance -/

/-- **A growing noise-free tumour model.** The controlled tumour model with mitosis rate
`K_B = 3`, every other rate `0` (no nutrient or drug consumption, no transfer or death, no removal
of dead cells, `K_R = 0`), total density `N = 1`, diffusion coefficients `D₁ = D₂ = 1` and no
noise on any equation. Its volume source is `h = 3 p`.

Source: an instance of the model of S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization*
73 (2024) 2745–2789, arXiv:2307.09574, Section 3, equations (31)–(41). -/
def growthModel : TumourModel 0 where
  K₁ := fun _ => 0
  K₂ := fun _ => 0
  K₃ := fun _ => 0
  K₄ := fun _ => 0
  KA := fun _ => 0
  KB := fun _ => 3
  KD := fun _ => 0
  KP := fun _ => 0
  KQ := fun _ => 0
  G₁ := fun _ => 0
  G₂ := fun _ => 0
  KR := 0
  N := 1
  N_pos := one_pos
  D₁ := 1
  D₂ := 1
  D₁_pos := one_pos
  D₂_pos := one_pos
  noiseC := fun _ _ => 0
  noiseW := fun _ _ => 0
  noiseP := fun _ _ => 0
  noiseQ := fun _ _ => 0
  noiseA := fun _ _ => 0
  noiseR := fun _ => 0

/-- **Initial and boundary data of the growing instance.** Constant nutrient and drug profiles
and boundary values `c₀ = c₁ = w₀ = w₁ = 1`, only proliferating cells (`p₀ = 1`, `q₀ = a₀ = 0`),
and initial radius `η₀ = 1`.

Source: an instance of the data of S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization*
73 (2024) 2745–2789, arXiv:2307.09574, Section 3, equations (30)–(41). -/
def growthData : InitialData where
  c₀ := fun _ => 1
  w₀ := fun _ => 1
  p₀ := fun _ => 1
  q₀ := fun _ => 0
  a₀ := fun _ => 0
  c₁ := fun _ => 1
  w₁ := fun _ => 1
  η₀ := 1

/-- **Cost data of the growing instance.** Zero penalty weights and zero targets.

Source: an instance of the cost functional of S. Esmaili, M. R. Eslahchi, D. F. M. Torres,
*Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 4. -/
def growthCost : CostData := ⟨0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩

/-- **Control bounds of the growing instance.** The interior sources lie in `[-1, 1]` and the
boundary supplies in `[0, 0]`.

Source: an instance of the admissible sets of S. Esmaili, M. R. Eslahchi, D. F. M. Torres,
*Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 4, equations (53)–(56). -/
def growthBounds : ControlBounds := ⟨fun _ _ => -1, fun _ _ => 1, fun _ _ => -1, fun _ _ => 1,
  fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- **The zero control.** No interior source and no boundary supply.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (53)–(67). -/
def blowUpControl : Control := ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩

/-! ## The reaction terms and velocities of the instance -/

/-- **Volume source of the growing instance.** `h = (K_B p - K_R a) / N = 3 p`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equation (12). -/
theorem source_growthModel (S : State) (ρ τ : ℝ) : growthModel.source S ρ τ = 3 * S.p ρ τ := by
  simp [TumourModel.source, Rates.volumeSource, growthModel]

/-- **Growth term of proliferating cells in the growing instance.**
`G₁ = η² ((K_B - h) p) = 3 η² p (1 - p)`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, definitions after equation (27). -/
theorem proliferatingGrowth_growthModel (η c w p q a : ℝ) :
    growthModel.proliferatingGrowth η c w p q a = 3 * η ^ 2 * (p * (1 - p)) := by
  simp only [Rates.proliferatingGrowth, Rates.volumeSource, growthModel]
  ring

/-- **Boundary velocity of the growing instance.** `u(1, τ) = 3 η(τ)² ∫₀¹ ρ² p(ρ, τ) dρ`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equation (67). -/
theorem velocity_one_growthModel (S : State) (τ : ℝ) :
    growthModel.velocity S 1 τ = 3 * S.η τ ^ 2 * ∫ ρ in (0 : ℝ)..1, ρ ^ 2 * S.p ρ τ := by
  simp only [TumourModel.velocity, radialVelocity, source_growthModel, one_pow, inv_one, mul_one]
  rw [show (fun s => s ^ 2 * (3 * S.p s τ)) = fun s => 3 * (s ^ 2 * S.p s τ) from
    funext fun s => by ring, intervalIntegral.integral_const_mul]
  ring

/-- **Flux of the transport velocity of the growing instance.**
`ρ² v(ρ, τ) = 3 η(τ)² (∫₀^ρ s² p(s, τ) ds - ρ³ ∫₀¹ s² p(s, τ) ds)` for every `ρ`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 3, equations (24)–(25) and (41). -/
theorem sq_mul_cellVelocity_growthModel (S : State) (ρ τ : ℝ) :
    ρ ^ 2 * growthModel.cellVelocity S ρ τ = 3 * S.η τ ^ 2 *
      ((∫ s in (0 : ℝ)..ρ, s ^ 2 * S.p s τ) - ρ ^ 3 * ∫ s in (0 : ℝ)..1, s ^ 2 * S.p s τ) := by
  have hv : ρ ^ 2 * growthModel.velocity S ρ τ =
      3 * S.η τ ^ 2 * ∫ s in (0 : ℝ)..ρ, s ^ 2 * S.p s τ := by
    rw [TumourModel.velocity, sq_mul_radialVelocity]
    simp only [source_growthModel]
    rw [show (fun s => s ^ 2 * (3 * S.p s τ)) = fun s => 3 * (s ^ 2 * S.p s τ) from
      funext fun s => by ring, intervalIntegral.integral_const_mul]
    ring
  simp only [TumourModel.cellVelocity, transportVelocity, velocity_one_growthModel]
  linear_combination hv

private theorem continuous_clip (lo hi : ℝ) : Continuous (clip lo hi) := by
  unfold clip
  fun_prop

private theorem radialDeriv_const (k : ℝ) : radialDeriv (fun _ _ => k) = fun _ _ => 0 :=
  funext fun ρ => funext fun τ => by simp [radialDeriv]

private theorem radialLaplacian_const (k ρ τ : ℝ) : radialLaplacian (fun _ _ => k) ρ τ = 0 := by
  simp [radialLaplacian, radialDeriv_const]

private theorem radialSobolev_const (p T k : ℝ) : RadialSobolev p T (fun _ _ => k) := by
  have hdd : radialDeriv (radialDeriv (fun _ _ => k)) = fun _ _ => 0 := by
    rw [radialDeriv_const, radialDeriv_const]
  refine ⟨continuousOn_const, fun _ _ _ _ => differentiableWithinAt_const _, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [radialDeriv_const]
    exact continuousOn_const
  · rw [radialDeriv_const]
    exact Filter.Eventually.of_forall fun _ =>
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  · exact Filter.Eventually.of_forall fun _ =>
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  · rw [hdd]
    exact MemLp.zero'
  · rw [radialDeriv_const]
    simp only [mul_zero]
    exact MemLp.zero'
  · simp only [deriv_const]
    exact MemLp.zero'

/-- A constant field solves a noise-free radial parabolic problem without forcing. -/
private theorem isPathwiseParabolic_const {p T D k : ℝ} {X F : ℝ → ℝ → ℝ} {κ y₀ yb : ℝ → ℝ}
    (hX : ∀ ρ τ, X ρ τ = 0) (hκ : ∀ ρ, κ ρ = 0) (hF : ∀ ρ τ, F ρ τ = 0) (h₀ : ∀ ρ, y₀ ρ = k)
    (hb : ∀ τ, yb τ = k) : IsPathwiseParabolic p T D X κ (fun _ _ => k) F 0 y₀ yb := by
  refine ⟨?_, fun ρ _ => (h₀ ρ).symm, fun τ _ => ⟨(hb τ).symm, by rw [radialDeriv_const]⟩,
    Filter.Eventually.of_forall fun z => ?_⟩
  · simp only [hX, neg_zero, Real.exp_zero, one_mul]
    exact radialSobolev_const p T k
  · simp only [hX, hκ, hF, radialLaplacian_const, neg_zero, Real.exp_zero, one_mul, mul_zero,
      add_zero, zero_mul, sub_zero]
    exact hasDerivAt_const _ _

/-- A constant field solves a noise-free transport problem without forcing. -/
private theorem isPathwiseTransport_const {T k : ℝ} {X F : ℝ → ℝ → ℝ} {κ y₀ : ℝ → ℝ}
    (hX : ∀ ρ τ, X ρ τ = 0) (hκ : ∀ ρ, κ ρ = 0) (hF : ∀ ρ τ, F ρ τ = 0) (h₀ : ∀ ρ, y₀ ρ = k) :
    IsPathwiseTransport T X κ (fun _ _ => k) F 0 y₀ := by
  refine ⟨continuousOn_const, fun _ _ _ _ => differentiableWithinAt_const _, ?_,
    fun ρ _ τ _ => ?_⟩
  · rw [radialDeriv_const]
    exact continuousOn_const
  · simp [hX, hκ, hF, h₀]

private theorem holderParabolicTwo_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (S : Set (E × ℝ)) (k : ℝ) : HolderParabolicTwo α S (fun _ : E × ℝ => k) :=
  ⟨fun _ => contDiff_const, fun _ => differentiable_const _, ⟨0, by simp⟩, ⟨0, by simp⟩,
    ⟨0, fun _ _ _ _ => by
      beta_reduce
      rw [show (fderiv ℝ fun _ : E => k) = fun _ => 0 from funext fun _ => fderiv_const_apply k]
      simp only [fderiv_const_apply, sub_self, zero_mul]
      exact ContinuousLinearMap.opNorm_zero.le⟩, ⟨0, by simp⟩⟩

private theorem holderOne_const (β T k : ℝ) : HolderOne β T (fun _ => k) :=
  ⟨differentiable_const _, 0, fun s _ t _ => by simp⟩

/-! ## Finite rescaled-time blow-up -/

/-- **The growing instance blows up before rescaled time `1/2`.** For every sample path `B`,
exponent `p`, horizon `T` and control `u`, if `S` is a pathwise solution on `[0, T]` of the
controlled state system of the growing instance (`K_B = 3`, all other rates `0`, `N = 1`, no
noise, `p₀ = 1`, `q₀ = a₀ = 0`, `η₀ = 1`), then `T < 1/2`. The mass `M(τ) = ∫₀¹ ρ² p(ρ, τ) dρ`
satisfies `M' = 3 η² M (1 - 3 M)` with `M(0) = 1/3`, hence `M ≡ 1/3`, and the radius then solves
`η' = η³` with `η(0) = 1`, whose solution `(1 - 2 τ)^{-1/2}` leaves every bounded set as
`τ → 1/2`.

Source: derived here from the model of S. Esmaili, M. R. Eslahchi, D. F. M. Torres,
*Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 3, equations (28)–(29), (41) and
Section 4, equations (63)–(67). -/
theorem lt_half_of_isPathwiseState {B : ℝ → Fin 1 → ℝ} {p T : ℝ} {u : Control} {S : State}
    (hS : growthModel.IsPathwiseState growthData B p T u S) : T < 1 / 2 := by
  rcases lt_or_ge T 0 with hT | hT
  · linarith
  obtain ⟨-, -, ⟨hPc, hPd, hDc, hPeq⟩, -, -, hEc, hEeq⟩ := hS
  -- The equations of the proliferating density and of the radius, without noise.
  have hX : ∀ ρ τ, noiseExponent growthModel.noiseP B ρ τ = 0 := fun ρ τ => by
    simp [noiseExponent, growthModel]
  have hκ : ∀ ρ, itoCorrection growthModel.noiseP ρ = 0 := fun ρ => by
    simp [itoCorrection, growthModel]
  have hP : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 T, S.p ρ τ = 1 + ∫ s in (0 : ℝ)..τ,
      (-(growthModel.cellVelocity S ρ s * radialDeriv S.p ρ s) +
        3 * S.η s ^ 2 * (S.p ρ s * (1 - S.p ρ s))) := by
    intro ρ hρ τ hτ
    have h := hPeq ρ hρ τ hτ
    simp only [hX, hκ, neg_zero, Real.exp_zero, one_mul, zero_mul, sub_zero,
      proliferatingGrowth_growthModel] at h
    simpa [growthData] using h
  have hB : ∀ τ, growthModel.radiusNoise B τ = 0 := fun τ => by
    simp [TumourModel.radiusNoise, growthModel]
  have hr : growthModel.radiusCorrection = 0 := by
    simp [TumourModel.radiusCorrection, growthModel]
  have hE : ∀ τ ∈ Icc 0 T,
      S.η τ = 1 + ∫ s in (0 : ℝ)..τ, S.η s * growthModel.velocity S 1 s := by
    intro τ hτ
    have h := hEeq τ hτ
    simp only [hB, hr, neg_zero, Real.exp_zero, one_mul, zero_mul, sub_zero] at h
    simpa [growthData] using h
  -- Continuous extensions of the state from the rectangle to the whole plane.
  have hmem : ∀ z : ℝ × ℝ, (clip 0 1 z.1, clip 0 T z.2) ∈ rectangle T :=
    fun z => ⟨clip_mem zero_le_one _, clip_mem hT _⟩
  have hcl : Continuous fun z : ℝ × ℝ => (clip 0 1 z.1, clip 0 T z.2) :=
    ((continuous_clip 0 1).comp continuous_fst).prodMk ((continuous_clip 0 T).comp continuous_snd)
  obtain ⟨P, hPdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun ρ s => S.p (clip 0 1 ρ) (clip 0 T s) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ f : ℝ → ℝ → ℝ,
      f = fun ρ s => radialDeriv S.p (clip 0 1 ρ) (clip 0 T s) := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ f : ℝ → ℝ, f = fun s => S.η (clip 0 T s) := ⟨_, rfl⟩
  have hPcont : Continuous (Function.uncurry P) := by
    rw [hPdef]
    exact hPc.comp_continuous hcl hmem
  have hDcont : Continuous (Function.uncurry D) := by
    rw [hDdef]
    exact hDc.comp_continuous hcl hmem
  have hEcont : Continuous E := by
    rw [hEdef]
    exact hEc.comp_continuous (continuous_clip 0 T) fun s => clip_mem hT s
  have hPeqP : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T, P ρ s = S.p ρ s := fun ρ hρ s hs => by
    simp only [hPdef, clip_of_mem hρ, clip_of_mem hs]
  have hDeqD : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T, D ρ s = radialDeriv S.p ρ s :=
    fun ρ hρ s hs => by simp only [hDdef, clip_of_mem hρ, clip_of_mem hs]
  have hEeqE : ∀ s ∈ Icc 0 T, E s = S.η s := fun s hs => by simp only [hEdef, clip_of_mem hs]
  have hPslice : ∀ s, Continuous fun ρ => P ρ s := fun s =>
    hPcont.comp (continuous_id.prodMk continuous_const)
  have hDslice : ∀ s, Continuous fun ρ => D ρ s := fun s =>
    hDcont.comp (continuous_id.prodMk continuous_const)
  -- The primitive `I(ρ, s) = ∫₀^ρ r² P(r, s) dr` and the mass `I(1, s)`.
  obtain ⟨I, hIdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun ρ s => ∫ r in (0 : ℝ)..ρ, r ^ 2 * P r s :=
    ⟨_, rfl⟩
  have hIcont : Continuous (Function.uncurry I) := by
    rw [hIdef]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun z r => r ^ 2 * P r z.2)
      ((continuous_snd.pow 2).mul
        (hPcont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
      continuous_fst
  have hIslice : ∀ s, Continuous fun ρ => I ρ s := fun s =>
    hIcont.comp (continuous_id.prodMk continuous_const)
  have hMcont : Continuous fun s => I 1 s := hIcont.comp (continuous_const.prodMk continuous_id)
  have hIderiv : ∀ ρ s, HasDerivAt (fun r => I r s) (ρ ^ 2 * P ρ s) ρ := by
    intro ρ s
    have hc : Continuous fun r => r ^ 2 * P r s := (continuous_id.pow 2).mul (hPslice s)
    simp only [hIdef]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hIzero : ∀ s, I 0 s = 0 := fun s => by simp only [hIdef, intervalIntegral.integral_same]
  have hIeq : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T,
      I ρ s = ∫ r in (0 : ℝ)..ρ, r ^ 2 * S.p r s := by
    intro ρ hρ s hs
    simp only [hIdef]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hρ.1] at hr
    simp only [hPeqP r ⟨hr.1, hr.2.trans hρ.2⟩ s hs]
  -- The integrand `ρ² F(ρ, s)` of the mass balance, extended continuously.
  obtain ⟨Ψ, hΨdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun ρ s =>
      -(3 * E s ^ 2 * (I ρ s - ρ ^ 3 * I 1 s) * D ρ s) +
        3 * E s ^ 2 * (ρ ^ 2 * (P ρ s * (1 - P ρ s))) := ⟨_, rfl⟩
  have hΨcont : Continuous (Function.uncurry Ψ) := by
    rw [hΨdef]
    have hE2 : Continuous fun z : ℝ × ℝ => E z.2 := hEcont.comp continuous_snd
    have hI1 : Continuous fun z : ℝ × ℝ => I 1 z.2 := hMcont.comp continuous_snd
    exact (((continuous_const.mul (hE2.pow 2)).mul
      (hIcont.sub ((continuous_fst.pow 3).mul hI1))).mul hDcont).neg.add
      ((continuous_const.mul (hE2.pow 2)).mul
        ((continuous_fst.pow 2).mul (hPcont.mul (continuous_const.sub hPcont))))
  have hΨeq : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T,
      ρ ^ 2 * (-(growthModel.cellVelocity S ρ s * radialDeriv S.p ρ s) +
        3 * S.η s ^ 2 * (S.p ρ s * (1 - S.p ρ s))) = Ψ ρ s := by
    intro ρ hρ s hs
    have hcv := sq_mul_cellVelocity_growthModel S ρ s
    rw [hΨdef]
    simp only
    rw [hEeqE s hs, hIeq ρ hρ s hs, hIeq 1 ⟨zero_le_one, le_rfl⟩ s hs, hDeqD ρ hρ s hs,
      hPeqP ρ hρ s hs]
    linear_combination (-radialDeriv S.p ρ s) * hcv
  -- Integration by parts: `∫₀¹ Ψ(ρ, s) dρ = 3 E(s)² M(s) (1 - 3 M(s))`.
  have hG : ∀ s, ∫ ρ in (0 : ℝ)..1, Ψ ρ s = 3 * E s ^ 2 * I 1 s * (1 - 3 * I 1 s) := by
    intro s
    have hPs := hPslice s
    have hDs := hDslice s
    have hIs := hIslice s
    set c := 3 * E s ^ 2 with hc
    have hu : ∀ ρ, HasDerivAt (fun r => c * (I r s - r ^ 3 * I 1 s))
        (c * (ρ ^ 2 * P ρ s - 3 * ρ ^ 2 * I 1 s)) ρ := by
      intro ρ
      have := ((hIderiv ρ s).sub ((hasDerivAt_pow 3 ρ).mul_const (I 1 s))).const_mul c
      convert this using 2
    have hv : ∀ ρ ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r => P r s) (D ρ s) ρ := by
      intro ρ hρ
      have hs' : clip 0 T s ∈ Icc 0 T := clip_mem hT s
      have hρ' : ρ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hρ
      have hd := ((hPd _ hs' ρ hρ').hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hρ.1 hρ.2)
      have hDρ : D ρ s = radialDeriv S.p ρ (clip 0 T s) := by simp only [hDdef, clip_of_mem hρ']
      rw [hDρ]
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hρ.1 hρ.2] with r hr
      simp only [hPdef, clip_of_mem hr]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun r => c * (I r s - r ^ 3 * I 1 s)) (v := fun r => P r s)
      (u' := fun ρ => c * (ρ ^ 2 * P ρ s - 3 * ρ ^ 2 * I 1 s)) (v' := fun ρ => D ρ s)
      (a := 0) (b := 1)
      (by fun_prop : Continuous fun r => c * (I r s - r ^ 3 * I 1 s)).continuousOn
      hPs.continuousOn (fun ρ _ => hu ρ) (fun ρ hρ => hv ρ (by simpa using hρ))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hDs.intervalIntegrable _ _)
    simp only [hIzero, one_pow, one_mul, sub_self, mul_zero, zero_mul, zero_pow (three_ne_zero),
      zero_sub] at hibp
    have hint₁ : IntervalIntegrable (fun ρ => -(c * (I ρ s - ρ ^ 3 * I 1 s) * D ρ s))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
    have hint₂ : IntervalIntegrable (fun ρ => c * (ρ ^ 2 * (P ρ s * (1 - P ρ s)))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint₃ : IntervalIntegrable
        (fun ρ => c * (ρ ^ 2 * P ρ s - 3 * ρ ^ 2 * I 1 s) * P ρ s) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    calc ∫ ρ in (0 : ℝ)..1, Ψ ρ s
        = (∫ ρ in (0 : ℝ)..1, -(c * (I ρ s - ρ ^ 3 * I 1 s) * D ρ s)) +
            ∫ ρ in (0 : ℝ)..1, c * (ρ ^ 2 * (P ρ s * (1 - P ρ s))) := by
          rw [← intervalIntegral.integral_add hint₁ hint₂, hΨdef]
      _ = (∫ ρ in (0 : ℝ)..1, c * (ρ ^ 2 * P ρ s - 3 * ρ ^ 2 * I 1 s) * P ρ s) +
            ∫ ρ in (0 : ℝ)..1, c * (ρ ^ 2 * (P ρ s * (1 - P ρ s))) := by
          rw [intervalIntegral.integral_neg, hibp, neg_neg]
      _ = ∫ ρ in (0 : ℝ)..1, (c * (1 - 3 * I 1 s)) * (ρ ^ 2 * P ρ s) := by
          rw [← intervalIntegral.integral_add hint₃ hint₂]
          exact intervalIntegral.integral_congr fun ρ _ => by ring
      _ = 3 * E s ^ 2 * I 1 s * (1 - 3 * I 1 s) := by
          rw [intervalIntegral.integral_const_mul, hIdef, hc]
          ring
  -- The mass balance `M(τ) = 1/3 + ∫₀^τ 3 E² M (1 - 3 M)` on `[0, T]`.
  have hmass : ∀ τ ∈ Icc 0 T,
      I 1 τ = 1 / 3 + ∫ s in (0 : ℝ)..τ, 3 * E s ^ 2 * I 1 s * (1 - 3 * I 1 s) := by
    intro τ hτ
    have hΨτ : Continuous fun ρ => ∫ s in (0 : ℝ)..τ, Ψ ρ s :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨcont 0 τ
    calc I 1 τ = ∫ ρ in (0 : ℝ)..1, (ρ ^ 2 + ∫ s in (0 : ℝ)..τ, Ψ ρ s) := by
          rw [hIeq 1 ⟨zero_le_one, le_rfl⟩ τ hτ]
          refine intervalIntegral.integral_congr fun ρ hρ => ?_
          rw [uIcc_of_le zero_le_one] at hρ
          rw [hP ρ hρ τ hτ, mul_add, mul_one, ← intervalIntegral.integral_const_mul]
          congr 1
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le hτ.1] at hs
          exact hΨeq ρ hρ s ⟨hs.1, hs.2.trans hτ.2⟩
      _ = 1 / 3 + ∫ ρ in (0 : ℝ)..1, ∫ s in (0 : ℝ)..τ, Ψ ρ s := by
          rw [intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable _ _)
            (hΨτ.intervalIntegrable _ _), integral_pow]
          norm_num
      _ = 1 / 3 + ∫ s in (0 : ℝ)..τ, ∫ ρ in (0 : ℝ)..1, Ψ ρ s := by
          rw [intervalIntegral_intervalIntegral_swap]
          exact (hΨcont.continuousOn.integrableOn_compact
            (isCompact_uIcc.prod isCompact_uIcc)).mono_set
            (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
      _ = 1 / 3 + ∫ s in (0 : ℝ)..τ, 3 * E s ^ 2 * I 1 s * (1 - 3 * I 1 s) := by
          simp only [hG]
  -- Grönwall: `M ≡ 1/3` on `[0, T]`.
  have hk : Continuous fun s => -9 * E s ^ 2 * I 1 s :=
    (continuous_const.mul (hEcont.pow 2)).mul hMcont
  have hn : Continuous fun s => I 1 s - 1 / 3 := hMcont.sub continuous_const
  have hNderiv : ∀ τ, HasDerivAt (fun τ => ∫ s in (0 : ℝ)..τ, -9 * E s ^ 2 * I 1 s *
      (I 1 s - 1 / 3)) (-9 * E τ ^ 2 * I 1 τ * (I 1 τ - 1 / 3)) τ := by
    intro τ
    have hc := hk.mul hn
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hnN : ∀ τ ∈ Icc 0 T, I 1 τ - 1 / 3 =
      ∫ s in (0 : ℝ)..τ, -9 * E s ^ 2 * I 1 s * (I 1 s - 1 / 3) := by
    intro τ hτ
    rw [hmass τ hτ, add_sub_cancel_left]
    exact intervalIntegral.integral_congr fun s _ => by ring
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hk.continuousOn (s := Icc 0 T))
  have hM : ∀ τ ∈ Icc 0 T, I 1 τ = 1 / 3 := by
    intro τ hτ
    have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := T)
      (f := fun τ => I 1 τ - 1 / 3) (f' := fun τ => -9 * E τ ^ 2 * I 1 τ * (I 1 τ - 1 / 3))
      (K := K) hn.continuousOn
      (fun x hx => by
        refine (hNderiv x).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (hnN x (Ico_subset_Icc_self hx))
        filter_upwards [Icc_mem_nhdsGE hx.2] with y hy
        exact hnN y ⟨hx.1.trans hy.1, hy.2⟩)
      (by
        change I 1 0 - 1 / 3 = 0
        rw [hmass 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same]
        ring)
      (fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK x (Ico_subset_Icc_self hx)) (norm_nonneg _))
      τ hτ
    linarith [h0]
  -- The radius solves `η = 1 + ∫₀^τ η³` on `[0, T]`.
  obtain ⟨R, hRdef⟩ : ∃ f : ℝ → ℝ, f = fun τ => 1 + ∫ s in (0 : ℝ)..τ, E s ^ 3 := ⟨_, rfl⟩
  have hRderiv : ∀ τ, HasDerivAt R (E τ ^ 3) τ := by
    intro τ
    have hc : Continuous fun s => E s ^ 3 := hEcont.pow 3
    rw [hRdef]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add 1
  have hER : ∀ τ ∈ Icc 0 T, E τ = R τ := by
    intro τ hτ
    rw [hEeqE τ hτ, hE τ hτ, hRdef]
    simp only
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hτ.1] at hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
    rw [velocity_one_growthModel, ← hIeq 1 ⟨zero_le_one, le_rfl⟩ s hs', hM s hs', hEeqE s hs']
    ring
  have hR0 : R 0 = 1 := by rw [hRdef]; simp
  -- The Riccati inequality for `-R²` forces `T < 1/2`.
  have key := riccati_sub_lt_of_neg (u := fun τ => -R τ ^ 2) (v := fun τ => -(2 * R τ * E τ ^ 3))
    (a := 0) (t := T) (d := 1 / 2) (by norm_num) (by rw [hR0]; norm_num)
    (fun τ _ => ((hRderiv τ).continuousAt.pow 2).neg.continuousWithinAt)
    (fun τ _ => by
      convert ((hRderiv τ).pow 2).neg using 1
      push_cast
      ring)
    (fun τ hτ => by
      rw [hER τ (Ioo_subset_Icc_self hτ)]
      apply le_of_eq
      ring)
  rw [hR0] at key
  norm_num at key
  linarith

/-! ## The blow-up time is exactly `1/2` -/

/-- **Explicit radius of the growing instance.** `η(τ) = (1 - 2 τ)^{-1/2}`, the solution of
`η' = η³`, `η(0) = 1`, on `τ < 1/2`.

Source: derived here from S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024)
2745–2789, arXiv:2307.09574, Section 4, equation (67). -/
def blowUpRadius (τ : ℝ) : ℝ := (√(1 - 2 * τ))⁻¹

/-- **Explicit state of the growing instance.** Nutrient and drug concentrations `c = w = 1`,
proliferating density `p = 1`, quiescent and dead densities `q = a = 0`, and the radius
`η(τ) = (1 - 2 τ)^{-1/2}`.

Source: derived here from S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024)
2745–2789, arXiv:2307.09574, Section 4, equations (57)–(67). -/
def blowUpState : State :=
  ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 0, fun _ _ => 0, blowUpRadius⟩

/-- **The explicit radius solves `η' = η³`.** For `τ < 1/2`, `η(τ) = (1 - 2 τ)^{-1/2}` has
derivative `η(τ)³`.

Source: derived here from S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024)
2745–2789, arXiv:2307.09574, Section 4, equation (67). -/
theorem hasDerivAt_blowUpRadius {τ : ℝ} (hτ : τ < 1 / 2) :
    HasDerivAt blowUpRadius (blowUpRadius τ ^ 3) τ := by
  have hpos : 0 < 1 - 2 * τ := by linarith
  have hsq : 0 < √(1 - 2 * τ) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) τ := by
    simpa using ((hasDerivAt_id τ).const_mul 2).const_sub 1
  have h2 := (h1.sqrt hpos.ne').inv hsq.ne'
  unfold blowUpRadius
  convert h2 using 1
  field_simp

/-- **The growing instance has a pathwise state before rescaled time `1/2`.** For every sample
path `B`, exponent `p` and horizon `T < 1/2`, the explicit state (`c = w = p = 1`, `q = a = 0`,
`η(τ) = (1 - 2 τ)^{-1/2}`) is a pathwise solution on `[0, T]` of the controlled state system of
the growing instance with the zero control.

Source: derived here from the model of S. Esmaili, M. R. Eslahchi, D. F. M. Torres,
*Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 4, equations (57)–(67). -/
theorem isPathwiseState_blowUpState {B : ℝ → Fin 1 → ℝ} {p T : ℝ} (hT : T < 1 / 2) :
    growthModel.IsPathwiseState growthData B p T blowUpControl blowUpState := by
  have hX : ∀ ρ τ, noiseExponent (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ)) B ρ τ = 0 :=
    fun ρ τ => by simp [noiseExponent]
  have hκ : ∀ ρ, itoCorrection (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ)) ρ = 0 :=
    fun ρ => by simp [itoCorrection]
  have hd : radialDeriv blowUpState.p = fun _ _ => 0 := radialDeriv_const 1
  have hv : ∀ τ, growthModel.velocity blowUpState 1 τ = blowUpRadius τ ^ 2 := by
    intro τ
    rw [velocity_one_growthModel]
    simp [blowUpState, integral_pow]
    ring
  refine ⟨isPathwiseParabolic_const (k := 1) hX hκ (fun ρ τ => ?_) (fun _ => rfl) (fun τ => ?_),
    isPathwiseParabolic_const (k := 1) hX hκ (fun ρ τ => ?_) (fun _ => rfl) (fun τ => ?_),
    isPathwiseTransport_const (k := 1) hX hκ (fun ρ τ => ?_) (fun _ => rfl),
    isPathwiseTransport_const (k := 0) hX hκ (fun ρ τ => ?_) (fun _ => rfl),
    isPathwiseTransport_const (k := 0) hX hκ (fun ρ τ => ?_) (fun _ => rfl), ?_, fun τ hτ => ?_⟩
  · simp [blowUpState, radialDeriv_const, Rates.nutrientUptake, growthModel, blowUpControl]
  · simp [growthData, blowUpControl]
  · simp [blowUpState, radialDeriv_const, Rates.drugUptake, growthModel, blowUpControl]
  · simp [growthData, blowUpControl]
  · rw [hd, proliferatingGrowth_growthModel]
    simp [blowUpState]
  · simp [blowUpState, radialDeriv_const, Rates.quiescentGrowth, Rates.volumeSource, growthModel]
  · simp [blowUpState, radialDeriv_const, Rates.deadGrowth, Rates.volumeSource, growthModel]
  · exact fun τ hτ => (hasDerivAt_blowUpRadius (hτ.2.trans_lt hT)).continuousAt.continuousWithinAt
  · have hB : ∀ τ, growthModel.radiusNoise B τ = 0 := fun τ => by
      simp [TumourModel.radiusNoise, growthModel]
    have hr : growthModel.radiusCorrection = 0 := by
      simp [TumourModel.radiusCorrection, growthModel]
    have hint : ∫ s in (0 : ℝ)..τ, blowUpRadius s ^ 3 = blowUpRadius τ - blowUpRadius 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
      · rw [uIcc_of_le hτ.1] at hx
        exact hasDerivAt_blowUpRadius (hx.2.trans_lt (hτ.2.trans_lt hT))
      · refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [uIcc_of_le hτ.1] at hx
        exact ((hasDerivAt_blowUpRadius (hx.2.trans_lt (hτ.2.trans_lt hT))).continuousAt.pow
          3).continuousWithinAt
    simp only [hB, hr, hv, neg_zero, Real.exp_zero, one_mul, zero_mul, sub_zero]
    rw [show (fun s => blowUpState.η s * blowUpRadius s ^ 2) = fun s => blowUpRadius s ^ 3 from
      funext fun s => by simp only [blowUpState]; ring, hint]
    simp [blowUpState, growthData, blowUpRadius]

/-- **The maximal horizon of the growing instance is `1/2`.** For every sample path `B` and
exponent `p`, the controlled state system of the growing instance with the zero control has a
pathwise solution on `[0, T]` exactly when `T < 1/2`.

Source: derived here from the model of S. Esmaili, M. R. Eslahchi, D. F. M. Torres,
*Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 4, equations (57)–(67). -/
theorem exists_isPathwiseState_iff {B : ℝ → Fin 1 → ℝ} {p T : ℝ} :
    (∃ S, growthModel.IsPathwiseState growthData B p T blowUpControl S) ↔ T < 1 / 2 :=
  ⟨fun ⟨_, hS⟩ => lt_half_of_isPathwiseState hS,
    fun hT => ⟨blowUpState, isPathwiseState_blowUpState hT⟩⟩

/-! ## The state system is not solvable on every horizon -/

/-- **The growing instance satisfies the hypotheses of the source's theorems.** Assumption 3.1,
the initial conditions (30) and the hypotheses on the control data hold for the growing instance,
its cost data and its control bounds, with Hölder exponent `α = 1/2` and exponent `p = 6`.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Assumption 3.1, equation (30) and Section 4, equations (53)–(56). -/
theorem hypotheses_growth : Hypotheses growthModel growthData growthCost growthBounds (1 / 2) 6 :=
  have hnoise : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)) ∧ deriv (fun _ : ℝ => (0 : ℝ)) 0 = 0 ∧
      (0 : ℝ) = 0 := ⟨contDiff_const, by simp, rfl⟩
  { α_pos := by norm_num
    α_lt_one := by norm_num
    five_lt_p := by norm_num
    η₀_pos := by norm_num [growthData]
    rates_smooth := ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const,
      contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const,
      contDiff_const, contDiff_const⟩
    cells_smooth := ⟨contDiff_const, contDiff_const, contDiff_const⟩
    nutrient_trace := ⟨fun _ => 1, fun _ _ => holderParabolicTwo_const _ _ _, fun _ _ => rfl,
      fun _ _ _ _ => rfl⟩
    drug_trace := ⟨fun _ => 1, fun _ _ => holderParabolicTwo_const _ _ _, fun _ _ => rfl,
      fun _ _ _ _ => rfl⟩
    boundary_nonneg := fun _ _ => ⟨by norm_num [growthData], by norm_num [growthData]⟩
    noise_smooth := fun _ => ⟨hnoise, hnoise, hnoise, hnoise, hnoise⟩
    nutrient_initial := fun _ _ => ⟨by norm_num [growthData], le_rfl⟩
    drug_initial := fun _ _ => ⟨by norm_num [growthData], le_rfl⟩
    initial_flux := ⟨by simp [growthData], by simp [growthData]⟩
    initial_compat := ⟨rfl, rfl⟩
    cells_initial := fun _ _ => by norm_num [growthData, growthModel]
    interior_data := fun _ _ => ⟨holderParabolicTwo_const _ _ _, holderParabolicTwo_const _ _ _,
      holderParabolicTwo_const _ _ _, holderParabolicTwo_const _ _ _,
      holderParabolicTwo_const _ _ _, holderParabolicTwo_const _ _ _⟩
    boundary_data := fun _ _ => ⟨holderOne_const _ _ _, holderOne_const _ _ _,
      holderOne_const _ _ _, holderOne_const _ _ _, holderOne_const _ _ _, holderOne_const _ _ _⟩
    bounds_start := ⟨rfl, rfl, rfl, rfl⟩
    bounds_ordered := ⟨fun _ _ _ _ => by norm_num [growthBounds],
      fun _ _ => by norm_num [growthBounds]⟩ }

/-- **The zero control is admissible for the growing instance.** On every horizon `T` and for
every exponent `p`, the zero control lies in `𝒞_ad × 𝒲_ad × 𝒞¹_ad × 𝒲¹_ad` for the bounds of the
growing instance.

Source: S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789,
arXiv:2307.09574, Section 4, equations (53)–(56). -/
theorem blowUpControl_admissible (T p : ℝ) : blowUpControl.Admissible T p growthBounds :=
  ⟨⟨continuousOn_const, fun _ _ _ _ => by norm_num [growthBounds, blowUpControl]⟩,
    ⟨continuousOn_const, fun _ _ _ _ => by norm_num [growthBounds, blowUpControl]⟩,
    mem_boundaryAdmissible_of_contDiff contDiff_const rfl fun _ _ => ⟨le_rfl, le_rfl⟩,
    mem_boundaryAdmissible_of_contDiff contDiff_const rfl fun _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- **Pathwise states do not exist on every horizon.** There are a tumour model, initial and
boundary data, cost data and control bounds satisfying the hypotheses of the source's theorems
(`Hypotheses`, with `α = 1/2` and `p = 6`) and a continuous path `B` with `B(0) = 0` along which
it is false that for every horizon `T > 0` and every admissible control `u` the controlled
stochastic system has a pathwise solution `S` with every pathwise solution equal to `S` on
`[0, 1] × [0, T]`. For the growing instance the zero control is admissible and
has no pathwise solution on `[0, 1]`.

Source: derived here from the model of S. Esmaili, M. R. Eslahchi, D. F. M. Torres,
*Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Assumption 3.1 and Section 4, equations
(53)–(67). -/
theorem not_forall_existsUnique_isPathwiseState :
    ∃ (M : TumourModel 0) (I : InitialData) (W : CostData) (Bd : ControlBounds) (α p : ℝ),
      Hypotheses M I W Bd α p ∧ ∃ B : ℝ → Fin 1 → ℝ, Continuous B ∧ B 0 = 0 ∧
        ¬ ∀ T > 0, ∀ u : Control, u.Admissible T p Bd →
          ∃ S, M.IsPathwiseState I B p T u S ∧
            ∀ S', M.IsPathwiseState I B p T u S' → S'.EqOnDomain T S := by
  refine ⟨growthModel, growthData, growthCost, growthBounds, 1 / 2, 6, hypotheses_growth,
    fun _ _ => 0, continuous_const, rfl, fun h => ?_⟩
  obtain ⟨S, hS, -⟩ := h 1 one_pos blowUpControl (blowUpControl_admissible 1 6)
  have := lt_half_of_isPathwiseState hS
  norm_num at this

end

end Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumourBlowUp

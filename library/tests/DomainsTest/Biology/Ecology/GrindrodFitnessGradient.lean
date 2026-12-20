/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.GrindrodFitnessGradient
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.NormNum

/-! # Tests for Grindrod's two-species fitness-gradient dispersal model

* The fecundity of a concrete choice of parameters.
* The interaction types on concrete parameter signs: competition (`A₂ > 0`, `a₂ > 0`),
  intraguild predation (`A₂ > 0`, `a₂ < 0`) and predator–prey (`A₂ = 0`, `a₂ < 0`), and that the
  three types exclude one another.
* Uses of `grindrodFitnessGradientDispersal`: the balance law for the total population, the zero
  normal flux on the boundary, and the velocity for `ε = 0`.
* A concrete instance of all the hypotheses of `grindrodFitnessGradientDispersal` and of
  `BalanceHypotheses`, an equilibrium on the open unit disk, to which the theorem applies.
-/

namespace DomainsTest.Biology.Ecology.GrindrodFitnessGradient

open MeasureTheory WantedExt.Biology.GrindrodFitnessGradientWanted
open scoped InnerProductSpace

/-- Parameters whose second species has resource `A₂` and interaction coefficient `a₂`, all
other rates and coefficients being `1` (with `δᵢ = 1 / 2`, `εᵢ = 0` and no hazard). -/
private noncomputable def params (A₂ a₂ : ℝ) : Parameters where
  r _ := 1
  δ _ := 1 / 2
  ε _ := 0
  A := ![fun _ => 1, fun _ => A₂]
  d _ _ := 0
  a := ![1, a₂]
  b _ := 1

-- The fecundity of the first species is `1 - u₁ - u₂`.
example (A₂ a₂ : ℝ) (u : Fin 2 → ℝ → Plane → ℝ) (t : ℝ) (x : Plane) :
    fecundity (params A₂ a₂) u 0 t x = 1 - u 0 t x - u 1 t x := by
  simp [fecundity, params]

-- The parameters are admissible on any domain.
example (Ω : Set Plane) (A₂ a₂ : ℝ) (hA : 0 ≤ A₂) : AdmissibleParameters Ω (params A₂ a₂) := by
  refine ⟨fun i => ⟨by simp [params], by simp [params], by norm_num [params], by simp [params]⟩,
    fun i x _ => ⟨?_, by simp [params]⟩, by simp [params], by simp [params]⟩
  fin_cases i
  · simp [params]
  · simpa [params] using hA

-- With `A₂ > 0` and `a₂ > 0` the species compete.
example : HasInteractionType Set.univ (params 1 1) .competition :=
  ⟨fun _ _ => by simp [params], by simp [params], by simp [params], by simp [params],
    fun _ _ => by simp [params], by simp [params]⟩

-- With `A₂ > 0` and `a₂ < 0` the second species is an intraguild predator.
example : HasInteractionType Set.univ (params 1 (-1)) .intraguildPredation :=
  ⟨fun _ _ => by simp [params], by simp [params], by simp [params], by simp [params],
    fun _ _ => by simp [params], by simp [params]⟩

-- With `A₂ = 0` and `a₂ < 0` the second species is a predator of the first.
example : HasInteractionType Set.univ (params 0 (-1)) .predatorPrey :=
  ⟨fun _ _ => by simp [params], by simp [params], by simp [params], by simp [params],
    fun _ _ => by simp [params], by simp [params]⟩

-- Competing species are not predator and prey.
example : ¬ HasInteractionType Set.univ (params 1 1) .predatorPrey := fun h => by
  have := h.2.2.2.2.2
  norm_num [params] at this

-- An intraguild predator does not compete.
example : ¬ HasInteractionType Set.univ (params 1 (-1)) .competition := fun h => by
  have := h.2.2.2.2.2
  norm_num [params] at this

-- A predator without resource is not an intraguild predator.
example : ¬ HasInteractionType Set.univ (params 0 (-1)) .intraguildPredation := fun h => by
  have := h.2.2.2.2.1 0 (Set.mem_univ _)
  simp [params] at this

section Model

variable (Ω : Set Plane) (n : Plane → Plane) (p : Parameters)
  (u φ : Fin 2 → ℝ → Plane → ℝ) (w : Fin 2 → ℝ → Plane → Plane)
  (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
  (hn : HasOutwardNormal Ω n)
  (hp : AdmissibleParameters Ω p)
  (hu : ∀ i t x, 0 < t → x ∈ closure Ω → 0 ≤ u i t x)
  (hregularity : ∀ i t x, 0 < t → x ∈ closure Ω →
    ContDiffAt ℝ 2 (u i t) x ∧ ContDiffAt ℝ 2 (φ i t) x)
  (hvelocity : ∀ i t x, 0 < t → x ∈ closure Ω →
    HasGradientAt (φ i t) (w i t x) x)
  (hpopulation : ∀ i t x, 0 < t → x ∈ Ω →
    HasDerivAt (fun s => u i s x)
      (p.r i * u i t x * fecundity p u i t x +
        p.δ i * Laplacian.laplacian (u i t) x -
        divergence ℝ (fun y => u i t y • w i t y) x) t)
  (hsmoothing : ∀ i t x, 0 < t → x ∈ Ω →
    -p.ε i * Laplacian.laplacian (φ i t) x + φ i t x = fecundity p u i t x)
  (hneumann : ∀ i t x, 0 < t → x ∈ frontier Ω →
    ⟪n x, gradient (u i t) x⟫_ℝ = 0 ∧ ⟪n x, gradient (φ i t) x⟫_ℝ = 0)
include hΩ hn hp hu hregularity hvelocity hpopulation hsmoothing hneumann

-- Under the balance hypotheses, only reproduction changes the total population of a species.
example (σ : Measure Plane) (i : Fin 2) (t : ℝ) (ht : 0 < t)
    (hB : BalanceHypotheses Ω n σ p u w i t) :
    HasDerivAt (fun s => ∫ x in Ω, u i s x)
      (∫ x in Ω, p.r i * u i t x * fecundity p u i t x) t :=
  (grindrodFitnessGradientDispersal Ω n p u φ w hΩ hn hp hu hregularity hvelocity hpopulation
    hsmoothing hneumann).2.2.2.1 σ i t ht hB

-- The flux has zero normal component on the boundary: no individual crosses it.
example (i : Fin 2) (t : ℝ) (ht : 0 < t) (x : Plane) (hx : x ∈ frontier Ω) :
    ⟪n x, flux p u w i t x⟫_ℝ = 0 :=
  (grindrodFitnessGradientDispersal Ω n p u φ w hΩ hn hp hu hregularity hvelocity hpopulation
    hsmoothing hneumann).2.2.1 i t x ht hx

-- Without smoothing, individuals move up the gradient of their fecundity.
example (i : Fin 2) (t : ℝ) (ht : 0 < t) (x : Plane) (hx : x ∈ Ω) (hε : p.ε i = 0) :
    w i t x = gradient (fecundity p u i t) x :=
  ((grindrodFitnessGradientDispersal Ω n p u φ w hΩ hn hp hu hregularity hvelocity hpopulation
    hsmoothing hneumann).2.1 i t x ht hx hε).2.2

end Model

section Instance

/-! ### A concrete instance

All the hypotheses of `grindrodFitnessGradientDispersal`, and `BalanceHypotheses`, hold at once
for the following equilibrium, so none of them is vacuous: the open unit disk with its outward
unit normal; resources `1`, interaction coefficients `1`, `δᵢ = 1 / 2`, `εᵢ = 0` and no hazard;
the first species at density `1` and the second absent. Both fecundities are then `0`, and so
are the potentials and the velocities. -/

/-- The open unit disk. -/
private noncomputable def disk : Set Plane := Metric.ball 0 1

/-- The defining function `‖y‖² - 1` of the disk. -/
private noncomputable def diskFun (y : Plane) : ℝ := ‖y‖ ^ 2 - 1

/-- The outward unit normal of the disk, the normalized gradient of its defining function. -/
private noncomputable def diskNormal (x : Plane) : Plane :=
  ‖gradient diskFun x‖⁻¹ • gradient diskFun x

private theorem hasGradientAt_diskFun (x : Plane) : HasGradientAt diskFun ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const (1 : ℝ)
  have he : (InnerProductSpace.toDual ℝ Plane) ((2 : ℝ) • x) = 2 • innerSL ℝ x := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    simp [innerSL_apply_apply, nsmul_eq_mul]
  rw [he]
  exact h

private theorem disk_domain : IsOpen disk ∧ Bornology.IsBounded disk ∧ IsConnected disk :=
  ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    (convex_ball (0 : Plane) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩⟩

private theorem disk_outwardNormal : HasOutwardNormal disk diskNormal := by
  intro x hx
  rw [disk, frontier_ball (0 : Plane) one_ne_zero, mem_sphere_zero_iff_norm] at hx
  refine ⟨diskFun, ?_, ?_, ?_, ?_, rfl⟩
  · exact ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt
  · simp [diskFun, hx]
  · rw [(hasGradientAt_diskFun x).gradient]
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx
      exact zero_ne_one hx
    exact smul_ne_zero two_ne_zero hx0
  · refine Filter.Eventually.of_forall fun y => ?_
    simp only [disk, Metric.mem_ball, dist_zero_right, diskFun, sub_neg]
    constructor
    · intro h
      nlinarith [norm_nonneg y]
    · intro h
      nlinarith [norm_nonneg y]

/-- Resources `1`, interaction coefficients `1`, `δᵢ = 1 / 2`, `εᵢ = 0` and no hazard. -/
private noncomputable def eqParams : Parameters where
  r _ := 1
  δ _ := 1 / 2
  ε _ := 0
  A _ _ := 1
  d _ _ := 0
  a _ := 1
  b _ := 1

/-- The first species at density `1`, the second absent. -/
private noncomputable def eqDensity : Fin 2 → ℝ → Plane → ℝ := fun i _ _ => if i = 0 then 1 else 0

/-- The zero potentials. -/
private noncomputable def eqPotential : Fin 2 → ℝ → Plane → ℝ := fun _ _ _ => 0

/-- The zero velocities. -/
private noncomputable def eqVelocity : Fin 2 → ℝ → Plane → Plane := fun _ _ _ => 0

private theorem eq_fecundity (i : Fin 2) (t : ℝ) (x : Plane) :
    fecundity eqParams eqDensity i t x = 0 := by
  simp [fecundity, eqParams, eqDensity]

private theorem eq_admissible : AdmissibleParameters disk eqParams := by
  refine ⟨fun i => ⟨?_, ?_, ?_, ?_⟩, fun i x _ => ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [eqParams]

private theorem eq_nonneg : ∀ i t x, 0 < t → x ∈ closure disk → 0 ≤ eqDensity i t x := by
  intro i t x _ _
  unfold eqDensity
  split_ifs <;> norm_num

private theorem eq_regularity : ∀ i t x, 0 < t → x ∈ closure disk →
    ContDiffAt ℝ 2 (eqDensity i t) x ∧ ContDiffAt ℝ 2 (eqPotential i t) x :=
  fun _ _ _ _ _ => ⟨contDiffAt_const, contDiffAt_const⟩

private theorem eq_velocity : ∀ i t x, 0 < t → x ∈ closure disk →
    HasGradientAt (eqPotential i t) (eqVelocity i t x) x :=
  fun _ _ _ _ _ => hasGradientAt_const _ _

private theorem eq_population : ∀ i t x, 0 < t → x ∈ disk →
    HasDerivAt (fun s => eqDensity i s x)
      (eqParams.r i * eqDensity i t x * fecundity eqParams eqDensity i t x +
        eqParams.δ i * Laplacian.laplacian (eqDensity i t) x -
        divergence ℝ (fun y => eqDensity i t y • eqVelocity i t y) x) t := by
  intro i t x _ _
  have hlap : Laplacian.laplacian (eqDensity i t) x = 0 := by
    change Laplacian.laplacian (fun _ : Plane => if i = 0 then (1 : ℝ) else 0) x = 0
    simp
  have hdiv : divergence ℝ (fun y => eqDensity i t y • eqVelocity i t y) x = 0 := by
    simp [eqVelocity]
  rw [eq_fecundity, hlap, hdiv]
  simpa [eqDensity] using hasDerivAt_const t (if i = 0 then (1 : ℝ) else 0)

private theorem eq_smoothing : ∀ i t x, 0 < t → x ∈ disk →
    -eqParams.ε i * Laplacian.laplacian (eqPotential i t) x + eqPotential i t x =
      fecundity eqParams eqDensity i t x := by
  intro i t x _ _
  rw [eq_fecundity]
  simp [eqParams, eqPotential]

private theorem eq_neumann : ∀ i t x, 0 < t → x ∈ frontier disk →
    ⟪diskNormal x, gradient (eqDensity i t) x⟫_ℝ = 0 ∧
      ⟪diskNormal x, gradient (eqPotential i t) x⟫_ℝ = 0 := by
  intro i t x _ _
  refine ⟨?_, ?_⟩
  · have : gradient (eqDensity i t) x = 0 := (hasGradientAt_const _ _).gradient
    rw [this, inner_zero_right]
  · have : gradient (eqPotential i t) x = 0 := (hasGradientAt_const _ _).gradient
    rw [this, inner_zero_right]

private theorem eq_balance (σ : Measure Plane) (i : Fin 2) (t : ℝ) :
    BalanceHypotheses disk diskNormal σ eqParams eqDensity eqVelocity i t := by
  have hlap : Laplacian.laplacian (eqDensity i t) = fun _ => 0 := by
    funext x
    change Laplacian.laplacian (fun _ : Plane => if i = 0 then (1 : ℝ) else 0) x = 0
    simp
  have hflux : flux eqParams eqDensity eqVelocity i t = fun _ => 0 := by
    funext x
    have : gradient (eqDensity i t) x = 0 := (hasGradientAt_const _ _).gradient
    simp [flux, this, eqVelocity]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (integrableOn_const (by simp [disk])).congr_fun (fun _ _ => rfl)
      Metric.isOpen_ball.measurableSet
  · simp only [eq_fecundity, mul_zero]
    exact integrableOn_zero
  · rw [hlap]
    exact integrableOn_zero
  · simp [eqVelocity]
  · have hc : (fun s => ∫ x in disk, eqDensity i s x) = fun _ => ∫ x in disk, eqDensity i 0 x :=
      rfl
    have hd : (∫ x in disk, deriv (fun s => eqDensity i s x) t) = 0 := by
      simp [eqDensity]
    rw [hc, hd]
    exact hasDerivAt_const _ _
  · rw [hflux]
    simp

-- The theorem applies to the equilibrium: all its hypotheses hold.
example := grindrodFitnessGradientDispersal disk diskNormal eqParams eqDensity eqPotential
  eqVelocity disk_domain disk_outwardNormal eq_admissible eq_nonneg eq_regularity eq_velocity
  eq_population eq_smoothing eq_neumann

-- At the equilibrium the balance hypotheses hold too, and the balance law says that the total
-- population of each species does not change.
example (σ : Measure Plane) (i : Fin 2) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x in disk, eqDensity i s x) 0 t := by
  have h := (grindrodFitnessGradientDispersal disk diskNormal eqParams eqDensity eqPotential
    eqVelocity disk_domain disk_outwardNormal eq_admissible eq_nonneg eq_regularity eq_velocity
    eq_population eq_smoothing eq_neumann).2.2.2.1 σ i t ht (eq_balance σ i t)
  simpa [eq_fecundity] using h

end Instance

end DomainsTest.Biology.Ecology.GrindrodFitnessGradient

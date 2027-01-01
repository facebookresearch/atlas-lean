/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.RockPaperScissorsClosedOrbits
public import MathlibExt.Analysis.ODE.ControlAffineAveraging
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Lotka–Volterra loops and the averaged diffusion

On the simplex `S = {x ∈ [0, 1]³ : x₀ + x₁ + x₂ = 1}` (indices modulo 3), the cyclic
Lotka–Volterra flow `ẋᵢ = xᵢ (x_{i-1} - x_{i+1})` is the replicator equation of the
rock–paper–scissors matrix `rpsMatrix 1 1` of `Domains.Biology.Ecology.RockPaperScissors`
(`cyclic_rate_eq`). The flow conserves `z(x) = x₀ x₁ x₂`, and for `0 < z < 1/27` the interior
points with `z(x) = z` form one periodic orbit, the loop of level `z`. This module defines the
data of the diffusion obtained by averaging the stochastic cyclic Lotka–Volterra particle system
over these loops (Barré, Fernandez and Panel):

* `loopPoint z = (1/3, 1/3 + √(1/9 - 3z), 1/3 - √(1/9 - 3z))`, a point of the loop of level `z`
  (`loopPoint_inInterior`, `loopPoint_prod`);
* `loopOrbit z`, a solution of the flow from `loopPoint z` when one exists, and then periodic by
  `Domains.Biology.Ecology.RockPaperScissors.periodic_of_det_eq_zero` (`exists_period_loopOrbit`);
* `loopPeriod z`, the period `T(z)`: the infimum of the positive return times of
  `loopOrbit z` to `loopPoint z`;
* `loopMean z`, the loop average `m(z) = -⟨x₁ ẋ₀⟩_z`, with the time average over one period
  `MathlibExt.Analysis.ODE.ControlAffineAveraging.periodMean`;
* `averagedDrift a z = 3 (a m(z) - z)` and `averagedDiffusion z = 6 z m(z)`, the drift and the
  diffusion coefficient (the quantity under the square root of the noise amplitude) of the
  averaged SDE
  `dZ = 3 (a m(Z) - Z) dt + √(6 Z m(Z)) dW` on `(0, 1/27)`, whose generator is
  `3 (a m - z) f' + 3 z m f''`;
* `rescaledDrift a` and `rescaledDiffusion`, the coefficients of `W = 27 Z` on `(0, 1)`, the
  interval of `MathlibExt.Probability.Diffusion.BoundaryClassification` (`rescaled_generator`).

The diffusion coefficient follows the convention of
`MathlibExt.Probability.Diffusion.SpeedMeasure`: the generator is `(a / 2) f'' + b f'`, so `a` is
the quantity whose square root is the noise amplitude, here `6 z m(z)`.

## What is not claimed

The page states that `m(z)` is the same for every index `i` and equals `-A(z) / T(z)` for the
signed area `A(z)` of the loop; this module takes `i = 0` and proves neither identity. It does
not prove that solutions of the flow exist (`loopOrbit` falls back to a constant path when none
does), that `loopPeriod z` is positive or attained, nor any property of `loopMean`.

## References

* J. Barré, B. Fernandez and G. Panel, "Slow-fast dynamics in stochastic Lotka–Volterra
  systems", *Ann. Inst. Henri Poincaré Probab. Stat.* 61 (2025), 1878–1896,
  https://doi.org/10.1214/24-aihp1467, Section 2.5 (SDE (2)).
-/

@[expose] public section

open Set Matrix
open Domains.Biology.Ecology.RockPaperScissors MathlibExt.Biology.Dynamics
open MathlibExt.Analysis.ODE.ControlAffineAveraging

namespace Domains.Biology.Ecology.CyclicLotkaVolterraAveraging

/-- **Cyclic Lotka–Volterra flow.** `x` solves, for all times `t ≥ 0`, the replicator equation of
the rock–paper–scissors matrix `rpsMatrix 1 1` (all losses and wins equal to `1`), that is
`ẋᵢ = xᵢ (x_{i-1} - x_{i+1})` with indices modulo 3 (`cyclic_rate_eq`). -/
def IsCyclicSolution (x : ℝ → Fin 3 → ℝ) : Prop :=
  Replicator.IsSolution (fun y => rpsMatrix 1 1 *ᵥ y) x

/-- **The replicator field of `rpsMatrix 1 1` is the cyclic Lotka–Volterra field.** For every
`y` and every index `i`, `yᵢ ((A y)ᵢ - yᵀ A y) = yᵢ (y_{i-1} - y_{i+1})` for `A = rpsMatrix 1 1`,
with indices modulo 3. -/
theorem cyclic_rate_eq (y : Fin 3 → ℝ) (i : Fin 3) :
    y i * ((rpsMatrix 1 1 *ᵥ y) i -
        Replicator.meanFitness (fun y => rpsMatrix 1 1 *ᵥ y) y) =
      y i * (y (i - 1) - y (i + 1)) := by
  have hmean : Replicator.meanFitness (fun y => rpsMatrix 1 1 *ᵥ y) y = 0 := by
    simp only [Replicator.meanFitness, rpsMatrix_mulVec, Fin.sum_univ_three]
    simp
    ring
  rw [hmean, sub_zero, rpsMatrix_mulVec]
  have hm1 : (-1 : Fin 3) = 2 := by decide
  congr 1
  fin_cases i <;> simp [hm1] <;> ring

/-- **A point of the loop of level `z`.** `loopPoint z = (1/3, 1/3 + √(1/9 - 3z),
1/3 - √(1/9 - 3z))`. For `0 < z < 1/27` it lies in the interior of the simplex
(`loopPoint_inInterior`), and for `z ≤ 1/27` the product of its coordinates is `z`
(`loopPoint_prod`). -/
noncomputable def loopPoint (z : ℝ) : Fin 3 → ℝ :=
  ![1 / 3, 1 / 3 + Real.sqrt (1 / 9 - 3 * z), 1 / 3 - Real.sqrt (1 / 9 - 3 * z)]

/-- **The loop point is interior.** For `0 < z < 1/27`, every coordinate of `loopPoint z` is
positive and the coordinates sum to `1`. -/
theorem loopPoint_inInterior {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 27)) :
    InInterior (loopPoint z) := by
  obtain ⟨h0, h1⟩ := hz
  have hs0 := Real.sqrt_nonneg (1 / 9 - 3 * z)
  have hlt : Real.sqrt (1 / 9 - 3 * z) < 1 / 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith)
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [loopPoint] <;> linarith
  · simp [loopPoint, Fin.sum_univ_three]
    ring

/-- **The loop point is on the level `z`.** For `z ≤ 1/27`, the product of the coordinates of
`loopPoint z` is `z`. -/
theorem loopPoint_prod {z : ℝ} (hz : z ≤ 1 / 27) :
    loopPoint z 0 * loopPoint z 1 * loopPoint z 2 = z := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 9 - 3 * z by linarith)
  change (1 / 3 : ℝ) * (1 / 3 + Real.sqrt (1 / 9 - 3 * z)) *
    (1 / 3 - Real.sqrt (1 / 9 - 3 * z)) = z
  linear_combination (-1 / 3 : ℝ) * hsq

/-- **The orbit through the loop point.** A solution of the cyclic Lotka–Volterra flow
(`IsCyclicSolution`) starting at `loopPoint z`, chosen when one exists, and the constant path at
`loopPoint z` otherwise. Solutions from a given point agree for `t ≥ 0`
(`Domains.Biology.Dynamics.Replicator.eq_of_initial`). -/
noncomputable def loopOrbit (z : ℝ) : ℝ → Fin 3 → ℝ :=
  open Classical in
  if h : ∃ x, IsCyclicSolution x ∧ x 0 = loopPoint z then Classical.choose h
  else fun _ => loopPoint z

/-- **The chosen orbit solves the flow.** If some solution of the cyclic Lotka–Volterra flow
starts at `loopPoint z`, then `loopOrbit z` is one. -/
theorem loopOrbit_spec {z : ℝ} (h : ∃ x, IsCyclicSolution x ∧ x 0 = loopPoint z) :
    IsCyclicSolution (loopOrbit z) ∧ loopOrbit z 0 = loopPoint z := by
  unfold loopOrbit
  split_ifs
  exact Classical.choose_spec h

/-- **The orbit through the loop point is periodic.** For `0 < z < 1/27`, if some solution of
the cyclic Lotka–Volterra flow starts at `loopPoint z`, then there is `T > 0` with
`loopOrbit z (t + T) = loopOrbit z t` for every `t ≥ 0`. -/
theorem exists_period_loopOrbit {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 27))
    (h : ∃ x, IsCyclicSolution x ∧ x 0 = loopPoint z) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → loopOrbit z (t + T) = loopOrbit z t := by
  obtain ⟨hsol, h0⟩ := loopOrbit_spec h
  refine periodic_of_det_eq_zero 1 1 (fun _ => by norm_num) (fun _ => by norm_num) ?_ _ hsol ?_
  · rw [det_rpsMatrix]
    simp
  · rw [h0]
    exact loopPoint_inInterior hz

/-- **Period of the loop of level `z`.** `loopPeriod z` is the infimum of the times `τ > 0` with
`loopOrbit z τ = loopPoint z` (and `0` when there is none). This is the period `T(z)` of the
page; that the infimum is positive and attained is not proved here. -/
noncomputable def loopPeriod (z : ℝ) : ℝ :=
  sInf {τ : ℝ | 0 < τ ∧ loopOrbit z τ = loopPoint z}

/-- **Loop average `m(z)`.** `loopMean z = -(1 / T) ∫₀ᵀ x₁(t) ẋ₀(t) dt` with `T = loopPeriod z`
and `x = loopOrbit z`, the time average `periodMean` of `-x₁ ẋ₀` over one period. The velocity
`ẋ₀` is written as the flow's field `x₀ (x₂ - x₁)` (`cyclic_rate_eq` at `i = 0`). This is
`m(z) = -⟨x_{i+1} ẋᵢ⟩_z` of the page at `i = 0`. -/
noncomputable def loopMean (z : ℝ) : ℝ :=
  -periodMean (loopPeriod z) fun t =>
    loopOrbit z t 1 * (loopOrbit z t 0 * (loopOrbit z t 2 - loopOrbit z t 1))

/-- **Drift of the averaged SDE.** `averagedDrift a z = 3 (a m(z) - z)` with `m = loopMean`, the
drift of `dZ = 3 (a m(Z) - Z) dt + √(6 Z m(Z)) dW` for the switching rate `a`. -/
noncomputable def averagedDrift (a z : ℝ) : ℝ :=
  3 * (a * loopMean z - z)

/-- **Diffusion coefficient of the averaged SDE.** `averagedDiffusion z = 6 z m(z)` with
`m = loopMean`, the quantity under the square root of the noise amplitude `√(6 z m(z))`; half
of it, `3 z m(z)`, is the coefficient of `f''` in the generator. -/
noncomputable def averagedDiffusion (z : ℝ) : ℝ :=
  6 * z * loopMean z

/-- **Drift of the rescaled averaged SDE.** The drift `27 · 3 (a m(w/27) - w/27)` of `W = 27 Z`,
which lives on `(0, 1)` when `Z` lives on `(0, 1/27)`. -/
noncomputable def rescaledDrift (a w : ℝ) : ℝ :=
  27 * averagedDrift a (w / 27)

/-- **Diffusion coefficient of the rescaled averaged SDE.** The diffusion coefficient
`27² · 6 (w/27) m(w/27)` of `W = 27 Z`. -/
noncomputable def rescaledDiffusion (w : ℝ) : ℝ :=
  27 ^ 2 * averagedDiffusion (w / 27)

/-- **The rescaled generator is the averaged generator.** For `g(z) = f(27 z)` one has
`g'(z) = 27 f'(27 z)` and `g''(z) = 27² f''(27 z)`; accordingly, for all reals `f₁, f₂` and `w`,
`(rescaledDiffusion w / 2) f₂ + rescaledDrift a w f₁` equals
`3 (a m - z) (27 f₁) + 3 z m (27² f₂)` at `z = w / 27`, `m = loopMean z`, which is the page's
generator `3 (a m - z) g' + 3 z m g''` with `g' = 27 f₁` and `g'' = 27² f₂`. -/
theorem rescaled_generator (a w f₁ f₂ : ℝ) :
    rescaledDiffusion w / 2 * f₂ + rescaledDrift a w * f₁ =
      3 * (a * loopMean (w / 27) - w / 27) * (27 * f₁) +
        3 * (w / 27) * loopMean (w / 27) * (27 ^ 2 * f₂) := by
  unfold rescaledDiffusion rescaledDrift averagedDiffusion averagedDrift
  ring

end Domains.Biology.Ecology.CyclicLotkaVolterraAveraging

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.RandomReshuffling
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Random reshuffling tests

In one coordinate the two component losses below are `u² / 2` and `u`. With unit step size,
the first gradient step sets the coordinate to zero; the second subtracts one. Their order
therefore matters, and the four two-epoch histories give different pairs of prefix traces.
-/

namespace Cslib.MachineLearning

open scoped ENNReal

private abbrev Point := Fin 1 → ℝ

private def point (u : ℝ) : Point := fun _ => u

private abbrev coordinate : Point →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)

private noncomputable def losses (k : Fin 2) (x : Point) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) * (x 0) ^ 2 else x 0

private theorem hasFDerivAt_losses_zero (x : Point) :
    HasFDerivAt (losses 0) (x 0 • coordinate) x := by
  have h := ((coordinate.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
  convert h using 1
  · funext y
    simp [losses]
  · ext y
    simp [coordinate, smul_eq_mul]
    ring

private theorem hasFDerivAt_losses_one (x : Point) : HasFDerivAt (losses 1) coordinate x := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  rw [show losses 1 = fun y => y 0 from funext fun y => by simp [losses, h]]
  exact coordinate.hasFDerivAt

private theorem differentiable_losses (k : Fin 2) : Differentiable ℝ (losses k) := by
  intro x
  fin_cases k
  · exact (hasFDerivAt_losses_zero x).differentiableAt
  · exact (hasFDerivAt_losses_one x).differentiableAt

private noncomputable def run (T : ℕ) : RandomReshufflingData 2 1 T :=
  (randomReshuffling losses differentiable_losses 1 (by norm_num) (point 3) T).val

private abbrev forward : Equiv.Perm (Fin 2) := Equiv.refl _
private abbrev reverse : Equiv.Perm (Fin 2) := Equiv.swap 0 1

-- The component values at 4 are 8 and 4, so the objective is 6, not 12.
example : (run 2).objective (point 4) = 6 := by
  rw [run, randomReshuffling_objective, Fin.sum_univ_two]
  norm_num [losses, point]

-- Client: the next prefix at a symbolic position is determined by the component derivative.
private theorem step (u : ℝ) (π : Equiv.Perm (Fin 2)) (i : Fin 2) (L : Point →L[ℝ] ℝ)
    (h : HasFDerivAt (losses (π i)) L ((run 2).epoch (point u) π i.castSucc)) :
    (run 2).epoch (point u) π i.succ 0 = (run 2).epoch (point u) π i.castSucc 0 -
      1 * L (Pi.single 0 1) :=
  randomReshuffling_epoch_succ_apply _ _ _ _ h _

private theorem point_ext {x y : Point} (h : x 0 = y 0) : x = y := by
  funext j
  rw [Subsingleton.elim j (0 : Fin 1)]
  exact h

-- A quadratic step followed by a linear one gives u → 0 → -1.
private theorem forward_trace (u : ℝ) :
    (run 2).epoch (point u) forward = ![point u, point 0, point (-1)] := by
  have h₀ : (run 2).epoch (point u) forward 0 = point u :=
    randomReshuffling_epoch_zero _ _
  have h₁ : (run 2).epoch (point u) forward 1 = point 0 := by
    apply point_ext
    have h := step u forward 0 _ (hasFDerivAt_losses_zero _)
    change _ = (run 2).epoch (point u) forward 0 0 -
      1 * (((run 2).epoch (point u) forward 0 0) • coordinate) (Pi.single 0 1) at h
    rw [h₀] at h
    simpa [coordinate, point, smul_eq_mul] using h
  have h₂ : (run 2).epoch (point u) forward 2 = point (-1) := by
    apply point_ext
    have h := step u forward 1 _ (hasFDerivAt_losses_one _)
    change _ = (run 2).epoch (point u) forward 1 0 - 1 * coordinate (Pi.single 0 1) at h
    rw [h₁] at h
    simpa [coordinate, point] using h
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

-- Reversing the order gives u → u-1 → 0. The quadratic uses the new point.
private theorem reverse_trace (u : ℝ) :
    (run 2).epoch (point u) reverse = ![point u, point (u - 1), point 0] := by
  have h₀ : (run 2).epoch (point u) reverse 0 = point u :=
    randomReshuffling_epoch_zero _ _
  have h₁ : (run 2).epoch (point u) reverse 1 = point (u - 1) := by
    apply point_ext
    have h := step u reverse 0 coordinate (by
      simpa only [Equiv.swap_apply_left] using hasFDerivAt_losses_one _)
    change _ = (run 2).epoch (point u) reverse 0 0 - 1 * coordinate (Pi.single 0 1) at h
    rw [h₀] at h
    simpa [coordinate, point] using h
  have h₂ : (run 2).epoch (point u) reverse 2 = point 0 := by
    apply point_ext
    have h := step u reverse 1 _ (by
      simpa only [Equiv.swap_apply_right] using hasFDerivAt_losses_zero _)
    change _ = (run 2).epoch (point u) reverse 1 0 -
      1 * (((run 2).epoch (point u) reverse 1 0) • coordinate) (Pi.single 0 1) at h
    rw [h₁] at h
    simpa [coordinate, point, smul_eq_mul] using h
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

-- All four pairs, including both repeats, have mass 1/4. The outcomes were tabulated by hand.
example :
    (run 2).law (![forward, forward], ![point 3, point (-1), point (-1)],
      ![![point 3, point 0, point (-1)], ![point (-1), point 0, point (-1)]]) = (4 : ℝ≥0∞)⁻¹ ∧
    (run 2).law (![forward, reverse], ![point 3, point (-1), point 0],
      ![![point 3, point 0, point (-1)], ![point (-1), point (-2), point 0]]) = (4 : ℝ≥0∞)⁻¹ ∧
    (run 2).law (![reverse, forward], ![point 3, point 0, point (-1)],
      ![![point 3, point 2, point 0], ![point 0, point 0, point (-1)]]) = (4 : ℝ≥0∞)⁻¹ ∧
    (run 2).law (![reverse, reverse], ![point 3, point 0, point 0],
      ![![point 3, point 2, point 0], ![point 0, point (-1), point 0]]) = (4 : ℝ≥0∞)⁻¹ := by
  have mass : (↑(Nat.factorial 2 ^ 2) : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by norm_num [Nat.factorial]
  simp only [run, randomReshuffling_law_apply, mass]
  refine ⟨ite_eq_left ⟨rfl, ?_⟩, ite_eq_left ⟨rfl, ?_⟩,
    ite_eq_left ⟨rfl, ?_⟩, ite_eq_left ⟨rfl, ?_⟩⟩ <;>
    intro t <;> fin_cases t <;> constructor <;> first
    | rfl
    | exact (forward_trace _).symm
    | exact (show ![point 3, point 2, point 0] = (run 2).epoch (point 3) reverse from by
        simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using (reverse_trace 3).symm)
    | exact (show ![point (-1), point (-2), point 0] = (run 2).epoch (point (-1)) reverse from by
        simpa only [show (-1 : ℝ) - 1 = -2 by norm_num] using (reverse_trace (-1)).symm)
    | exact (show ![point 0, point (-1), point 0] = (run 2).epoch (point 0) reverse from by
        simpa only [zero_sub] using (reverse_trace 0).symm)

-- The right prefix traces do not rescue an incorrect final epoch start.
example : (run 2).law (![forward, forward], ![point 3, point (-1), point 17],
    ![![point 3, point 0, point (-1)], ![point (-1), point 0, point (-1)]]) = 0 := by
  rw [run, randomReshuffling_law_apply, ite_eq_right]
  intro h
  have hbad := congrFun (h.2 (1 : Fin 2)).2 (0 : Fin 1)
  change (17 : ℝ) = -1 at hbad
  norm_num at hbad

-- No epochs: the order and prefix histories are empty and the initial point has mass one.
example : (run 0).law (![], ![point 3], ![]) = 1 := by
  rw [run, randomReshuffling_law_apply, ite_eq_left ⟨rfl, fun t => Fin.elim0 t⟩]
  simp

private theorem differentiable_linear (_ : Fin 1) :
    Differentiable ℝ (fun x : Point => x 0) := coordinate.differentiable

private noncomputable def singletonRun : RandomReshufflingData 1 1 1 :=
  (randomReshuffling (fun _ x => x 0) differentiable_linear 2 (by norm_num) (point 7) 1).val

-- The only label has derivative 1. With step size 2 the only run is 7 → 5.
example : singletonRun.law (![Equiv.refl _], ![point 7, point 5], ![![point 7, point 5]]) = 1 := by
  have h₀ : singletonRun.epoch (point 7) (Equiv.refl _) 0 = point 7 :=
    randomReshuffling_epoch_zero _ _
  have h₁ : singletonRun.epoch (point 7) (Equiv.refl _) 1 = point 5 := by
    apply point_ext
    have h : singletonRun.epoch (point 7) (Equiv.refl _) 1 0 =
        singletonRun.epoch (point 7) (Equiv.refl _) 0 0 - 2 * coordinate (Pi.single 0 1) :=
      randomReshuffling_epoch_succ_apply (point 7) (Equiv.refl _) (0 : Fin 1)
        coordinate coordinate.hasFDerivAt 0
    rw [h₀] at h
    simpa [coordinate, point] using h.trans (by norm_num [coordinate, point])
  rw [singletonRun, randomReshuffling_law_apply, ite_eq_left]
  · norm_num [Nat.factorial]
  refine ⟨rfl, fun t => ?_⟩
  fin_cases t
  refine ⟨?_, rfl⟩
  funext i
  fin_cases i
  · exact h₀.symm
  · exact h₁.symm

end Cslib.MachineLearning

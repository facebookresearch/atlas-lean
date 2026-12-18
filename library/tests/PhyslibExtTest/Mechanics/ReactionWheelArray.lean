/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Mechanics.ReactionWheelArray
import Mathlib.Algebra.Order.Star.Real
import PhyslibExt.Units.EngineeringFrames

/-!
# Reaction-wheel array corollaries

`PhyslibExtTest.Mechanics.ReactionWheelArray.array_dynamics` specializes the dynamics theorem to
three orthogonal wheels with unit axial and body inertias. The examples check the sign of a
nonzero wheel torque, transport of a nonzero external torque, conservation of squared momentum,
and a nonzero bias torque with stationary wheel momentum.

`PhyslibExtTest.Mechanics.ReactionWheelArray.fourWheelAxes` and
`PhyslibExtTest.Mechanics.ReactionWheelArray.fourWheelMatrix` describe four non-coordinate unit
axes. The additional examples check a mixed reaction torque and a nonzero mixed momentum bias.
`PhyslibExtTest.Mechanics.ReactionWheelArray.fourWheelAxes_unit` verifies the unit-axis hypothesis.
-/

namespace PhyslibExtTest.Mechanics.ReactionWheelArray

open Matrix
open scoped BigOperators Matrix

private lemma array_dynamics
    (ω h τw τext : ℝ → Fin 3 → ℝ) (hω : Differentiable ℝ ω)
    (hh : ∀ t, HasDerivAt h (τw t) t)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t (v : Fin 3 → ℝ),
      HasDerivAt (fun s => (R s).1 *ᵥ v) ((R t).1 *ᵥ (ω t ⨯₃ v)) t) :
    (∀ t, (deriv (fun s => ω s + h s) t + ω t ⨯₃ (ω t + h t) = τext t) ↔
      (deriv ω t + ω t ⨯₃ (ω t + h t) = -τw t + τext t ∧ deriv h t = τw t)) ∧
    (∀ t, HasDerivAt (fun s => (R s).1 *ᵥ (ω s + h s))
      ((R t).1 *ᵥ (deriv (fun s => ω s + h s) t + ω t ⨯₃ (ω t + h t))) t) ∧
    ((∀ t, deriv (fun s => ω s + h s) t + ω t ⨯₃ (ω t + h t) = τext t) →
      (∀ t, τext t = 0) →
      (∀ t, HasDerivAt (fun s => (R s).1 *ᵥ (ω s + h s)) 0 t) ∧
      (∀ s t, (R s).1 *ᵥ (ω s + h s) = (R t).1 *ᵥ (ω t + h t))) ∧
    (∀ t, deriv ω t + ω t ⨯₃ (ω t + h t) = -τw t + τext t → τw t = 0 →
      deriv ω t + ω t ⨯₃ ω t = τext t - ω t ⨯₃ h t) := by
  classical
  have hAw : (Matrix.of (fun j i : Fin 3 => Pi.single i (1 : ℝ) j)) = 1 := by
    ext j i
    simp [Matrix.one_apply, Pi.single_apply]
  simpa only [hAw, Matrix.one_mulVec] using
    PhyslibExt.Physics.reactionWheelArray_dynamics 3 (by decide)
      (fun i => Pi.single i 1) (by intro i; simp [dotProduct, Pi.single_apply])
      (fun _ => 1) (by intro i; exact zero_lt_one)
      (1 + ∑ i : Fin 3, (1 : ℝ) • Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1))
      1 (by simp) Matrix.PosDef.one ω (fun t => h t - ω t) h τw τext
      (by intro t i; simp [dotProduct, Pi.single_apply]) hω hh R hR

example (ω h τw τext : ℝ → Fin 3 → ℝ) (hω : Differentiable ℝ ω)
    (hh : ∀ t, HasDerivAt h (τw t) t)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t (v : Fin 3 → ℝ),
      HasDerivAt (fun s => (R s).1 *ᵥ v) ((R t).1 *ᵥ (ω t ⨯₃ v)) t)
    (t : ℝ) (hbalance :
      deriv (fun s => ω s + h s) t + ω t ⨯₃ (ω t + h t) = τext t)
    (hbody : deriv ω t + ω t ⨯₃ (ω t + h t) = 0) (hdrive : τw t ≠ 0) :
    τext t = τw t ∧ τext t ≠ 0 := by
  have heq := ((array_dynamics ω h τw τext hω hh R hR).1 t).mp hbalance
  rw [hbody] at heq
  have hext : τext t = τw t := by
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg, add_comm] using heq.1.symm
  exact ⟨hext, hext ▸ hdrive⟩

example (ω h τw τext : ℝ → Fin 3 → ℝ) (hω : Differentiable ℝ ω)
    (hh : ∀ t, HasDerivAt h (τw t) t)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t (v : Fin 3 → ℝ),
      HasDerivAt (fun s => (R s).1 *ᵥ v) ((R t).1 *ᵥ (ω t ⨯₃ v)) t)
    (t : ℝ) (hbalance :
      deriv (fun s => ω s + h s) t + ω t ⨯₃ (ω t + h t) = τext t)
    (htorque : (R t).1 *ᵥ τext t ≠ 0) :
    deriv (fun s => (R s).1 *ᵥ (ω s + h s)) t ≠ 0 := by
  have hd := (array_dynamics ω h τw τext hω hh R hR).2.1 t
  rw [hbalance] at hd
  exact hd.deriv.symm ▸ htorque

example (ω h τw τext : ℝ → Fin 3 → ℝ) (hω : Differentiable ℝ ω)
    (hh : ∀ t, HasDerivAt h (τw t) t)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t (v : Fin 3 → ℝ),
      HasDerivAt (fun s => (R s).1 *ᵥ v) ((R t).1 *ᵥ (ω t ⨯₃ v)) t)
    (hbalance : ∀ t,
      deriv (fun s => ω s + h s) t + ω t ⨯₃ (ω t + h t) = τext t)
    (hfree : ∀ t, τext t = 0) (s t : ℝ) :
    (ω s + h s) ⬝ᵥ (ω s + h s) = (ω t + h t) ⬝ᵥ (ω t + h t) := by
  have hc := ((array_dynamics ω h τw τext hω hh R hR).2.2.1 hbalance hfree).2 s t
  have hs := Units.EngineeringFrames.bodyToInertialVec_dotProduct
    (R s) (ω s + h s) (ω s + h s)
  have ht := Units.EngineeringFrames.bodyToInertialVec_dotProduct
    (R t) (ω t + h t) (ω t + h t)
  dsimp only [Units.EngineeringFrames.bodyToInertialVec] at hs ht
  rw [← hs, ← ht, hc]

example (ω h τw τext : ℝ → Fin 3 → ℝ) (hω : Differentiable ℝ ω)
    (hh : ∀ t, HasDerivAt h (τw t) t)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t (v : Fin 3 → ℝ),
      HasDerivAt (fun s => (R s).1 *ᵥ v) ((R t).1 *ᵥ (ω t ⨯₃ v)) t)
    (t : ℝ) (hcoupled : deriv ω t + ω t ⨯₃ (ω t + h t) = -τw t + τext t)
    (hwheel : τw t = 0) (hstationary : deriv ω t = 0) (hbias : ω t ⨯₃ h t ≠ 0) :
    τext t = ω t ⨯₃ h t ∧ τext t ≠ 0 := by
  have heq := (array_dynamics ω h τw τext hω hh R hR).2.2.2 t hcoupled hwheel
  have hext : τext t = ω t ⨯₃ h t := by
    simpa only [hstationary, cross_self, add_zero, sub_eq_zero] using heq.symm
  exact ⟨hext, hext ▸ hbias⟩

private noncomputable def fourWheelAxes : Fin 4 → Fin 3 → ℝ :=
  ![![3 / 5, 4 / 5, 0], ![3 / 5, -4 / 5, 0], ![0, 3 / 5, 4 / 5], ![0, 3 / 5, -4 / 5]]

private noncomputable def fourWheelMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of (fun j i => fourWheelAxes i j)

private lemma fourWheelAxes_unit (i : Fin 4) : fourWheelAxes i ⬝ᵥ fourWheelAxes i = 1 := by
  fin_cases i <;> norm_num [fourWheelAxes, dotProduct, Fin.sum_univ_three]

example (ω τext : ℝ → Fin 3 → ℝ) (h τw : ℝ → Fin 4 → ℝ)
    (hω : Differentiable ℝ ω) (hh : ∀ t, HasDerivAt h (τw t) t)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t (v : Fin 3 → ℝ),
      HasDerivAt (fun s => (R s).1 *ᵥ v) ((R t).1 *ᵥ (ω t ⨯₃ v)) t)
    (t : ℝ) (hbalance :
      deriv (fun s => ω s + fourWheelMatrix *ᵥ h s) t +
        ω t ⨯₃ (ω t + fourWheelMatrix *ᵥ h t) = τext t)
    (hrate : ω t = 0) (hfree : τext t = 0) (hdrive : τw t = ![1, 2, 3, 4]) :
    deriv ω t = ![-9 / 5, -17 / 5, 4 / 5] := by
  have hd := PhyslibExt.Physics.reactionWheelArray_dynamics 4 (by decide)
    fourWheelAxes fourWheelAxes_unit (fun _ => 1) (fun _ => zero_lt_one)
    (1 + ∑ i : Fin 4, (1 : ℝ) • Matrix.vecMulVec (fourWheelAxes i) (fourWheelAxes i))
    1 (by simp) Matrix.PosDef.one ω
    (fun s i => h s i - fourWheelAxes i ⬝ᵥ ω s) h τw τext
    (by intro s i; simp) hω hh R hR
  have heq := ((hd.1 t).mp (by simpa only [Matrix.one_mulVec, fourWheelMatrix] using hbalance)).1
  simp only [Matrix.one_mulVec, hrate, map_zero, LinearMap.zero_apply, add_zero, hfree,
    hdrive] at heq
  rw [heq]
  ext i
  fin_cases i <;> norm_num [fourWheelMatrix, fourWheelAxes, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four]

example (ω τext : ℝ → Fin 3 → ℝ) (h τw : ℝ → Fin 4 → ℝ)
    (hω : Differentiable ℝ ω) (hh : ∀ t, HasDerivAt h (τw t) t)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t (v : Fin 3 → ℝ),
      HasDerivAt (fun s => (R s).1 *ᵥ v) ((R t).1 *ᵥ (ω t ⨯₃ v)) t)
    (t : ℝ) (hcoupled :
      deriv ω t + ω t ⨯₃ (ω t + fourWheelMatrix *ᵥ h t) =
        -(fourWheelMatrix *ᵥ τw t) + τext t)
    (hwheel : τw t = 0) (hstationary : deriv ω t = 0)
    (hrate : ω t = ![0, 0, 1]) (hmomentum : h t = ![1, 2, 3, 4]) :
    τext t = ![-17 / 5, 9 / 5, 0] := by
  have hd := PhyslibExt.Physics.reactionWheelArray_dynamics 4 (by decide)
    fourWheelAxes fourWheelAxes_unit (fun _ => 1) (fun _ => zero_lt_one)
    (1 + ∑ i : Fin 4, (1 : ℝ) • Matrix.vecMulVec (fourWheelAxes i) (fourWheelAxes i))
    1 (by simp) Matrix.PosDef.one ω
    (fun s i => h s i - fourWheelAxes i ⬝ᵥ ω s) h τw τext
    (by intro s i; simp) hω hh R hR
  have heq := hd.2.2.2 t (by simpa only [Matrix.one_mulVec, fourWheelMatrix] using hcoupled) hwheel
  have hext : τext t = ω t ⨯₃ (fourWheelMatrix *ᵥ h t) := by
    simpa only [Matrix.one_mulVec, hstationary, cross_self, add_zero, sub_eq_zero,
      fourWheelMatrix] using heq.symm
  rw [hext, hrate, hmomentum]
  ext i
  fin_cases i <;> norm_num [fourWheelMatrix, fourWheelAxes, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, cross_apply]

end PhyslibExtTest.Mechanics.ReactionWheelArray

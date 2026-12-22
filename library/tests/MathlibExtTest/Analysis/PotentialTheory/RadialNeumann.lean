/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PotentialTheory.RadialNeumann
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for radial Neumann data

The first Cartesian coordinate has radial derivative `cos θ` on both sides of the circle.
In particular, the exterior problem does not reverse the sign.
-/

open RadialNeumann Real
open MathlibExt.Analysis.AMR22Problem3027Wanted

example (side : Side) {a : ℝ} (ha : 0 < a) :
    IsSolution side a (fun x ↦ x 0) cos := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hp (D : Set (EuclideanSpace ℝ (Fin 2))) : IsHarmonicOn D p := by
    refine ⟨p.contDiff.contDiffOn, fun x _ ↦ ?_⟩
    have hd : fderiv ℝ p = Function.const _ p := funext fun _ ↦ p.fderiv
    simp [iteratedFDeriv_two_apply, hd, fderiv_const]
  refine ⟨ha, cos_periodic, hp _, fun q ↦ cos q.2,
    (continuous_cos.comp continuous_snd).continuousOn, ?_, fun _ ↦ rfl⟩
  intro r _ θ
  change HasDerivAt (fun s ↦ s * cos θ) (cos θ) r
  simpa using (hasDerivAt_id' r).mul_const (cos θ)

example {a : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {h : ℝ → ℝ}
    (hu : IsSolution .interior a u h) : ContDiffAt ℝ 2 u 0 := by
  exact hu.2.2.1.1.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < a by simpa using hu.1))

example {a : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {h : ℝ → ℝ}
    (hu : IsSolution .exterior a u h) : IsHarmonicOn {x | a < ‖x‖} u ∧ Continuous h :=
  ⟨hu.2.2.1, hu.continuous_datum⟩

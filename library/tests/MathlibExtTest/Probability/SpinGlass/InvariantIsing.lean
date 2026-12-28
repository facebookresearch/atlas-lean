/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SpinGlass.InvariantIsing

/-!
# Checks for rotated Ising pressure
-/

open MeasureTheory MathlibExt.Probability.InvariantIsing
open MathlibExt.Probability.SherringtonKirkpatrick (spin)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

variable {N : ℕ} [NeZero N]

-- With one negative spin the spectral term is halved but the field changes sign.
example (d c : ℝ) : energy (N := 1) (fun _ => d) (fun _ => c) 1 (fun _ => false) =
    d / 2 - c := by
  simp [energy, spin]
  ring

-- Averaging rather than summing the weights makes the zero model have zero pressure.
example (U : Matrix.orthogonalGroup (Fin N) ℝ) : pressure 0 0 U = 0 := by
  simp [pressure, energy]

-- Even dependent spectral and field data can be combined with an independent rotation.
example (ρ : ProbabilityMeasure ((Fin N → ℝ) × (Fin N → ℝ))) :
    IsConditionallyHaar (ρ.prod (rotationLaw N)) := by
  simp [IsConditionallyHaar]

example : (rotationLaw N).toMeasure.IsMulRightInvariant :=
  (eq_rotationLaw_iff _).mp rfl

example (c : Fin N → ℝ) : wasserstein 1 (empiricalLaw c) (empiricalLaw c) = 0 :=
  wasserstein_self zero_lt_one _

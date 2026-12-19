/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.HomogenizedField.MeanKernelEstimate
import DomainsTest.Biology.Neuroscience.HomogenizedField.TwoScale
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # Tests of signed population input and finite-time mean-kernel comparison -/

open Domains.Biology.Neuroscience.HomogenizedField MeasureTheory Set Real
open scoped BoundedContinuousFunction NNReal

noncomputable section

namespace HomogenizedFieldTest

private def network (f : Bool → FiringLaw) : Circuit where
  kernel q p := if q = p then flat else varying
  firing := f
  tau := 2
  tau_pos := by norm_num

private def signedNet := network fun q => if q then constantLaw (3 / 4) (by constructor <;> norm_num)
  else constantLaw (1 / 4) (by constructor <;> norm_num)

private theorem negative_drive (u : Bool → Site →ᵇ ℝ) (p a : Bool) (z : Site) :
    signedNet.drive a u p z = -(1 / 2) := by
  unfold Circuit.drive
  simp only [signedNet, network, Bool.false_eq_true, ↓reduceIte, constant_input]
  norm_num

private theorem logistic_negative (p a : Bool) (z : Site) :
    (network fun _ => logistic).drive a (fun q => BoundedContinuousFunction.const Site
      (if q then 1 else 0)) p z < 0 := by
  have h (k : Projection) (b : ℝ) : k.input a logistic
      (BoundedContinuousFunction.const Site b) z = logistic.rate b := by
    change (∫ w : Site, k.weight a w * logistic.rate b) = _
    rw [integral_mul_const, k.weight_mass, one_mul]
  simp only [Circuit.drive, network, Bool.false_eq_true, ↓reduceIte, h, sub_neg]
  exact logistic_active

private theorem logistic_zero_drive (p a : Bool) (z : Site) :
    (network fun _ => logistic).drive a (fun _ => 0) p z = 0 := by
  have h (k : Projection) : k.input a logistic 0 z = sigmoid 0 := by
    change (∫ w : Site, k.weight a w * sigmoid ((2 : ℝ) * (0 - 0))) = _
    rw [integral_mul_const, k.weight_mass]; norm_num
  simp [Circuit.drive, network, h]

private theorem logistic_full_mild (T : ℝ) :
    (network fun _ => logistic).IsMild false T (fun _ _ => 0) := by
  constructor
  · exact fun _ => continuousOn_const
  · intro p t _ z; simp [logistic_zero_drive]
  · intro p t _ z; simp [logistic_zero_drive]

private def zeroNet := network fun _ => constantLaw 0 ⟨le_rfl, zero_le_one⟩

private theorem zero_drive (u : Bool → Site →ᵇ ℝ) (p a : Bool) (z : Site) :
    zeroNet.drive a u p z = 0 := by simp [Circuit.drive, zeroNet, network, constant_input]

private theorem zero_line (T : ℝ) : zeroNet.IsLineMild T (fun _ _ => 0) := by
  have h (p : Bool) (x : ℝ) : zeroNet.lineDrive (fun _ => 0) p x = 0 := by
    simp [Circuit.lineDrive, zeroNet, network, constantLaw, convolution_mul]
  constructor
  · exact fun _ => continuousOn_const
  · intro p t _ x; simp [h p x]
  · intro p t _ x; simp [h p x]

private def free (t : ℝ) (p : Bool) : Site →ᵇ ℝ :=
  exp (-zeroNet.speed p * t) • BoundedContinuousFunction.const Site (if p then -2 else 1)

private theorem free_mild (T : ℝ) : zeroNet.IsMild false T free := by
  constructor
  · intro p; unfold free; fun_prop
  · intro p t _ z; simp [zero_drive]
  · intro p t _ z; simp [zero_drive, free]

private theorem unequal_start : separation (free 0) (fun _ => liftLine 0) = 3 := by
  have hz : liftLine 0 = 0 := rfl
  norm_num [separation, free, hz, dist_zero_right]

private theorem comparison_client (T : ℝ) (hT : 0 ≤ T) :
    separation (free T) (fun _ => liftLine 0) ≤
      (3 + (zeroNet.defect false + zeroNet.tau⁻¹ * zeroNet.defect true) * T) *
        exp (((1 + zeroNet.tau⁻¹) * zeroNet.gain) * T) := by
  simpa only [unequal_start] using finite_time_mean_kernel hT (free_mild T) (zero_line T)

private theorem initial_boundary : ‖free 0 false‖ = 1 := by simp [free]

private theorem unit_box_client (T t : ℝ) (ht : t ∈ Icc 0 T) : ‖free t false‖ ≤ 1 :=
  (free_mild T).unit_box ht initial_boundary.le

end HomogenizedFieldTest

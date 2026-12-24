/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OptimizedGallagerProduct
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open scoped BigOperators ENNReal
open InformationTheory MathlibExt.InformationTheory.GallagerExponent

namespace OptimizedGallagerProductTest

private theorem binary_id (p : PMF Bool) :
    gallagerE0 p (fun x : Bool => PMF.pure x) 1 =
      -Real.log (((p true).toReal)^2 + ((p false).toReal)^2) := by
  classical
  have hi (y : Bool) :
      gallagerInner p (fun x : Bool => PMF.pure x) 1 y = (p y).toReal := by
    unfold gallagerInner
    rw [Finset.sum_eq_single y]
    · simp [PMF.pure_apply]
    · intro x _ h
      simp [PMF.pure_apply, Ne.symm h]
    · simp
  unfold gallagerE0
  simp_rw [hi]
  rw [Fintype.sum_bool]
  norm_num [Real.rpow_two, add_comm]

example :
    let u := PMF.uniformFintype Bool
    let U := fun x : Bool × Bool => prodJoint (PMF.pure x.1) (PMF.pure x.2)
    (∀ s : PMF (Bool × Bool), gallagerE0 s U 1 ≤ 2 * Real.log 2) ∧
      gallagerE0 (prodJoint u u) U 1 = 2 * Real.log 2 := by
  let u := PMF.uniformFintype Bool
  let W : Bool → PMF Bool := fun x => PMF.pure x
  have hu (x : Bool) : (u x).toReal = (2 : ℝ)⁻¹ := by
    norm_num [u, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have huval : gallagerE0 u W 1 = Real.log 2 := by
    rw [show gallagerE0 u W 1 =
      -Real.log (((u true).toReal)^2 + ((u false).toReal)^2) from binary_id u,
      hu true, hu false, show ((2 : ℝ)⁻¹)^2 + ((2 : ℝ)⁻¹)^2 = (2 : ℝ)⁻¹ by norm_num,
      Real.log_inv, neg_neg]
  have hbest (p : PMF Bool) : gallagerE0 p W 1 ≤ gallagerE0 u W 1 := by
    rw [huval, show gallagerE0 p W 1 =
      -Real.log (((p true).toReal)^2 + ((p false).toReal)^2) from binary_id p]
    have hs : (p true).toReal + (p false).toReal = 1 := by
      simpa [Fintype.sum_bool, add_comm] using sum_toReal_eq_one p
    have hs2 : ((p true).toReal + (p false).toReal)^2 = 1 := by rw [hs]; norm_num
    have hfloor : (2 : ℝ)⁻¹ ≤ ((p true).toReal)^2 + ((p false).toReal)^2 := by
      nlinarith only [hs2, sq_nonneg ((p true).toReal - (p false).toReal)]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) hfloor
    rw [Real.log_inv] at h
    linarith
  have h := optimized_gallager_product W W (ρ := 1) (by norm_num) u u hbest hbest
  simpa only [huval, two_mul] using h


end OptimizedGallagerProductTest

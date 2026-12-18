/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.MolecularDynamics.AngularMomentumMatrices
import Mathlib.Tactic

/-!
# Checks for angular-momentum matrices

Spin one half: magnetic quantum numbers, the entries of the matrices of the angular momentum,
the rotations at angle zero, and the total angular momentum on a tensor product with spin zero.
-/

namespace DomainsTest.Chemistry.MolecularDynamics.AngularMomentumMatrices

open Domains.Chemistry.MolecularDynamics

example : magneticNumber 1 0 = -1 / 2 := by norm_num [magneticNumber]

example : magneticNumber 1 1 = 1 / 2 := by norm_num [magneticNumber]

example : magneticNumber 2 1 = 0 := by norm_num [magneticNumber]

example : angMomZReal 1 0 0 = -1 / 2 := by norm_num [angMomZReal, magneticNumber]

example : angMomZReal 1 0 1 = 0 := by simp [angMomZReal]

-- Spin one half: the raising operator sends spin down to spin up with coefficient 1.
example : raisingMatrix 1 1 0 = 1 := by norm_num [raisingMatrix, magneticNumber]

example : raisingMatrix 1 0 1 = 0 := by simp [raisingMatrix]

example : loweringMatrix 1 0 1 = 1 := by norm_num [loweringMatrix, magneticNumber]

-- Spin one: the raising operator from m = 0 to m = 1 has coefficient the square root of 2.
example : raisingMatrix 2 2 1 = Real.sqrt 2 := by norm_num [raisingMatrix, magneticNumber]

example : angMomXMatrix 1 0 1 = 1 / 2 := by
  norm_num [angMomXMatrix, raisingMatrix, loweringMatrix, magneticNumber]

example : angMomYMatrix 1 1 0 = 1 / (2 * Complex.I) := by
  norm_num [angMomYMatrix, raisingMatrix, loweringMatrix, magneticNumber]

example : angMomZMatrix 1 1 1 = 1 / 2 := by
  norm_num [angMomZMatrix, angMomZReal, magneticNumber]

example : su2RotX 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2RotX]

example : su2RotY 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2RotY]

example : su2RotZ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2RotZ]

-- Coupling spin one half to spin zero: the total J_z of spin up times spin zero is 1/2.
example : coupledAngMomApply 1 0 angMomZReal (fun ip => if ip = (1, 0) then 1 else 0) (1, 0) =
    1 / 2 := by
  norm_num [coupledAngMomApply, angMomZReal, magneticNumber, Matrix.diagonal_apply,
    Fin.sum_univ_two]

end DomainsTest.Chemistry.MolecularDynamics.AngularMomentumMatrices

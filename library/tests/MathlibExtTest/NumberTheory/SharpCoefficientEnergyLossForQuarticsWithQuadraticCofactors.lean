/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpCoefficientEnergyLossForQuarticsWithQuadraticCofactors

import Mathlib

open Finset MetaMathlibExt

example : (({-1, 1} : Finset ℤ) ×ˢ
    (Icc (-2 : ℤ) 2 ×ˢ (Icc (-2 : ℤ) 2 ×ˢ Icc (-2 : ℤ) 2))).card = 250 :=
  sharp_coefficient_energy_loss_for_quartics_with_quadratic_cofactors.2.1

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrivateSlopeEnergyQuadraticTwin
import Mathlib.Tactic

/-! # Uncalibrated derivative energy at evaluation sites

Vadhan builds codes by polynomial evaluation over finite fields. The real squared level and slope
measurements are introduced here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§5.1, Construction 5.14, p.
139)][vadhan2012pseudorandomness]. -/

namespace QuadraticTwinTest
open Polynomial MathlibExt.InformationTheory.PrivateSlopeEnergyQuadraticTwin

example : energy (X^2+1) 2 3 = energy (X^2-1) 3 3 := by
  norm_num [energy,derivative_pow]

end QuadraticTwinTest

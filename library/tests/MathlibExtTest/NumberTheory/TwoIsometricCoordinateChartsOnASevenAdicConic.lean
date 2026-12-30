/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoIsometricCoordinateChartsOnASevenAdicConic

open PadicInt MetaMathlibExt

example : letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ a : ℤ_[7], a ^ 2 + 13 = 0 ∧ toZModPow 3 a = 141 := by
  obtain ⟨_,_,_,_,a,_,_,_,A,_,B,_,_⟩ := two_isometric_coordinate_charts_on_a_seven_adic_conic
  exact ⟨a,A,B⟩

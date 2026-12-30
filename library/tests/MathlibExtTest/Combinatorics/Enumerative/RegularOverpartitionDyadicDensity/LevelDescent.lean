/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.LevelDescent

open MetaMathlibExt.RegularOverpartitionDyadicDensity CongruenceSubgroup UpperHalfPlane
open PowerSeries

-- Trace a constant from level six. This includes weight zero.
example : ∃ n : ℕ, (1 : PowerSeries (ZMod 2)) ∈ powerSpan levelThreeSeries n := by
  let f : ModularForm (Gamma0 (3 * 2)) (6 * ((0 : ℕ) : ℤ)) :=
    ModularForm.mcast (by simp) (1 : ModularForm (Gamma0 (3 * 2)) 0) rfl
  have h : qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) 1 := by
    rw [show f = _ from rfl, ModularForm.qExpansion_mcast, ModularForm.qExpansion_one, map_one]
  simpa only [map_one] using level_descent (M := 2) ⟨1, by decide⟩ 0 f 1 h

-- At level three the nonidentity set is empty.
example (d : ℕ) (f : ModularForm (Gamma0 3) (6 * (d : ℤ))) (a : PowerSeries ℤ)
    (ha : qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) a) :
    ∃ n : ℕ, PowerSeries.map (Int.castRingHom (ZMod 2)) a ∈ powerSpan levelThreeSeries n :=
  level_descent (M := 1) ⟨0, by decide⟩ d f a ha

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.DirichletSliceIntegrals
import Mathlib.NumberTheory.Real.Irrational

open Set BoxIntegral MathlibExt.Analysis.Integration DirichletSliceIntegrals

-- Rational and irrational heights select different horizontal sections.
example : heightSwitch (-3) 1 = -3 ∧ heightSwitch (-3) (Real.sqrt 2) = 0 := by
  have h : (1 : ℝ) ∈ range ((↑) : ℚ → ℝ) := ⟨1, by simp⟩
  exact ⟨indicator_of_mem h _, indicator_of_notMem irrational_sqrt_two _⟩

-- On a longer interval the negative slice reverses which value furnishes the upper bound.
example : lowerDarbouxIntegral (heightSwitch (-2)) 1 4 = -6 ∧
    upperDarbouxIntegral (heightSwitch (-2)) 1 4 = 0 := by
  obtain ⟨hl, hu, -⟩ := vertical_darboux (-2) (by norm_num : (1 : ℝ) < 4)
  exact ⟨hl.trans (by norm_num), hu.trans (by norm_num)⟩

example : RiemannIntegrable (heightSwitch 0) 0 1 ∧ ¬RiemannIntegrable (heightSwitch 1) 0 1 :=
  ⟨(vertical_darboux 0 zero_lt_one).2.2.mpr rfl,
    fun h => one_ne_zero ((vertical_darboux 1 zero_lt_one).2.2.mp h)⟩

local notation "X" => (Box.mk (ι := Fin 1) (fun _ => (-1 : ℝ)) (fun _ => 1) (fun _ => by norm_num))

-- Horizontal integration at a rational height vanishes, but the integrated vertical gap is one.
example : integral X IntegrationParams.Riemann (fun z => heightSwitch (z 0) 1)
      BoxAdditiveMap.volume = 0 ∧
    integral X IntegrationParams.Riemann (fun z => upperDarbouxIntegral (heightSwitch (z 0)) 0 1)
      BoxAdditiveMap.volume -
    integral X IntegrationParams.Riemann (fun z => lowerDarbouxIntegral (heightSwitch (z 0)) 0 1)
      BoxAdditiveMap.volume = 1 := by
  obtain ⟨hh, -, hu, hl⟩ := iterated_values
  exact ⟨(hh 1).integral_eq, by rw [hu.integral_eq, hl.integral_eq]; norm_num⟩

local notation "R" => (Box.mk (ι := Fin 2) ![-1, 0] 1
  (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩))

-- Even zero, the value of the horizontal iterated integral, is not a tagged integral on R.
example : ¬ HasIntegral R IntegrationParams.Riemann (fun z => heightSwitch (z 0) (z 1))
    BoxAdditiveMap.volume 0 := fun h => not_integrable_rectangle h.integrable

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.CommutingPhaseSIS
import Mathlib.Tactic.NormNum

/-! # Checks for the private and social SIS compartments -/

open Domains.Biology.Epidemiology.CommutingPhaseSIS

-- Different time fractions for susceptibles and infectives, with ratio-dependent social force.
example : commutingField (1 / 2) (1 / 3) (2 / 3) (fun _ i => 2 * i) (fun s i => i / (s + i))
    (commutingSusceptiblesAtDFE 60 (1 / 2) (1 / 3), 0) = 0 := by
  apply commutingField_diseaseFree
  · constructor <;> norm_num
  · simp
  · simp

-- An infective in the social phase returns at rate 3 and does not recover there.
example : (commutingField (1 / 2) (1 / 2) (1 / 3) (fun _ _ => 0) (fun _ _ => 0)
    (0, ![0, 0, 1])).2 2 = -3 := by
  norm_num [commutingField]

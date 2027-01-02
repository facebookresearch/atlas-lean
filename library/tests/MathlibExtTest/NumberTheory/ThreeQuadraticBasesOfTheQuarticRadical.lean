/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeQuadraticBasesOfTheQuarticRadical

open Module IntermediateField MetaMathlibExt

example : finrank ℚ ℚ⟮((Real.sqrt (1+Real.sqrt 2):ℝ):ℂ),Complex.I⟯ = 8 :=
  the_three_quadratic_base_changes_of_the_quartic_radical_one_plus_root_two.1

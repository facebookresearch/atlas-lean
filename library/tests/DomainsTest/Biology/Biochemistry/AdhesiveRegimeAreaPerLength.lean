/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.AdhesiveRegimeAreaPerLength

/-! # Checks for adhesive-regime area per unit interfacial length -/

open Domains.Biology.Biochemistry.TissueAdhesion

example : adhesiveRegimeAreaPerLength 1 ⟨2, zero_lt_two⟩ = 1 / 2 := by
  rw [adhesiveRegimeAreaPerLength, NNReal.coe_one]

example (interfaceLength : {l : ℝ // 0 < l}) :
    adhesiveRegimeAreaPerLength 0 interfaceLength = 0 := by
  simp [adhesiveRegimeAreaPerLength]

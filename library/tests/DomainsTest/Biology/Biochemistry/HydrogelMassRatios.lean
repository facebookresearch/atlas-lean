/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.HydrogelMassRatios
import Mathlib.Tactic.NormNum

/-! # Tests for the dry mass retention and water content of a hydrogel -/

namespace DomainsTest.Biology.Biochemistry.HydrogelMassRatios

open Domains.Biology.Biochemistry.HydrogelMassRatios
open Engineering.Process.Drying (wetBasis)

-- A gel that keeps half of its dry mass has stability `1 / 2`.
example : stability ⟨4, by norm_num⟩ 2 = 1 / 2 := by
  norm_num [stability]

-- A gel that keeps all of its dry mass has stability `1`.
example (D₀ : {x : ℝ // 0 < x}) : stability D₀ D₀.val = 1 := by
  simp [stability, D₀.property.ne']

-- The water content is the page's formula `(Wₜ - Dₜ) / Wₜ`, for every dry mass `Dₜ`.
example (Wₜ : {x : ℝ // 0 < x}) (Dₜ : ℝ) : waterContent Wₜ Dₜ = (Wₜ.val - Dₜ) / Wₜ.val := by
  simp [waterContent, wetBasis]

-- A wet mass of `5` with a dry mass of `1` has water content `4 / 5`.
example : waterContent ⟨5, by norm_num⟩ 1 = 4 / 5 := by
  norm_num [waterContent, wetBasis]

-- With no dry mass the water content is `1`, and with no water it is `0`.
example (Wₜ : {x : ℝ // 0 < x}) : waterContent Wₜ 0 = 1 := by
  simp [waterContent, wetBasis, Wₜ.property.ne']

example (Wₜ : {x : ℝ // 0 < x}) : waterContent Wₜ Wₜ.val = 0 := by
  simp [waterContent, wetBasis]

end DomainsTest.Biology.Biochemistry.HydrogelMassRatios

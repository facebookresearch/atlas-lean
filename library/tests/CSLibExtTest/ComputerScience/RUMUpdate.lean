/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.RUMUpdate

open RUM
open scoped NNReal

-- Equal logical and physical volumes give unit overhead.
example (u : ℝ) (hu : 0 < u) : updateOverhead ⟨u, hu⟩ (NNReal.mk u hu.le) = 1 :=
  div_self hu.ne'

-- Physical volume can vanish even though the denominator cannot.
example (u : {x : ℝ // 0 < x}) : updateOverhead u 0 = 0 := zero_div u.val

-- Multiplying by the logical size recovers the total physical volume.
example (u : {x : ℝ // 0 < x}) (w : ℝ≥0) : updateOverhead u w * u.val = (w : ℝ) :=
  div_mul_cancel₀ _ u.property.ne'

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HoltPulliamSourceSink
import Mathlib.Tactic.NormNum

/-! Tests for the Holt–Pulliam source–sink model: the threshold and the positive equilibrium of
a concrete parameter set, total abundance above the source's carrying capacity there, and, below
the threshold, the origin as the only nonnegative equilibrium. -/

namespace DomainsTest.Biology.Ecology.HoltPulliamSourceSink

open WantedExt.Biology.HoltPulliamSourceSinkWanted

/-- With `r1 = 2` and unit other rates, `θ = 1/2` and the positive equilibrium is `(3/4, 3/8)`. -/
example : theta 1 1 1 = 1 / 2 ∧ eqSource 2 1 1 1 1 = 3 / 4 ∧ eqSink 2 1 1 1 1 = 3 / 8 := by
  norm_num [theta, eqSource, eqSink]

/-- There total abundance exceeds the source's carrying capacity: `3/4 + 3/8 > 1`. -/
example : eqSource 2 1 1 1 1 + eqSink 2 1 1 1 1 > 1 := by
  obtain ⟨N1s, N2s, -, -, h1, h2, -, -, -, -, h⟩ :=
    (source_sink_persistence_threshold 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2.2 (by norm_num [theta])
  rw [← h1, ← h2]
  exact h (by norm_num)

/-- Below the threshold, `r1 = 1/4 < θ = 1/2`, the origin is the only nonnegative
equilibrium. -/
example (N1 N2 : ℝ) (h1 : 0 ≤ N1) (h2 : 0 ≤ N2) (h : IsEquilibrium (1 / 4) 1 1 1 1 N1 N2) :
    N1 = 0 ∧ N2 = 0 :=
  ((source_sink_persistence_threshold (1 / 4) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 (by norm_num [theta])).2.1 N1 N2 h1 h2 h

end DomainsTest.Biology.Ecology.HoltPulliamSourceSink

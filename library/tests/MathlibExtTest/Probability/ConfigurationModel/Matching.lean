/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ConfigurationModel.Matching

namespace ConfigurationModelMatchingTest

open WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

/-- A perfect matching has no fixed half-edge. -/
example {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) (h : HalfEdge d) : σ.1 h ≠ h :=
  (σ.2 h).1

end ConfigurationModelMatchingTest

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.VirusLyticAggressiveness

/-!
# Tests of the virus event kernel

A kernel of the virus model stays at the empty population.
-/

namespace DomainsTest.Biology.CancerGenomics.VirusLyticAggressiveness

open WantedExt.Biology.VirusLyticAggressivenessWanted
open scoped NNReal

example (p γ : PMF ℕ) (lambda : ℝ≥0) (P : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (hP : IsVirusKernel p γ lambda P) : P (0, 0) = PMF.pure (0, 0) := by
  simpa using hP (0, 0)

end DomainsTest.Biology.CancerGenomics.VirusLyticAggressiveness

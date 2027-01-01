/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Step

/-!
# The cumulative estimate with a constant trial family

If the initial mass already lies below the switching equilibrium, the only excess allowed
above that equilibrium comes from the penalty bound.
-/

open MeasureTheory Real
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

example {n : ℕ} {M : EntropyModel n} {K h ε δ C : ℝ}
    (t : M.Trajectory K h ε δ C (fun _ : Fin 1 => fun _ => 1))
    (h₀ : (t.u 0).mass ≤ M.P.lam * M.A * volume.real M.Ω / M.P.γ) (N : ℕ) :
    (t.u N).mass ≤ M.P.lam * M.A * volume.real M.Ω / M.P.γ +
      √(N * h * ε * ((t.u 0).total * exp (4 * C * N * h))) := by
  simpa only [max_eq_right h₀] using t.mass_bound 0 rfl N

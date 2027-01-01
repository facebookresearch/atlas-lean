/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Renewal

/-!
# Checks for the renewal bounds
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- The homogeneous equation has no spurious nonzero locally integrable solution.
example {a r t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t)
    (he : ∀ x ≥ 0, f x = renewal a r f x) : f t = 0 := by
  simpa using solve_renewal (g := fun _ ↦ 0) (a := a) (r := r) ht hf
    (fun x hx ↦ by rw [zero_add]; exact he x hx)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.CircleAverage

namespace MathlibExt.Analysis.Complex.HadamardProduct

example (p : ℕ → ℂ) {M : ℝ} (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖p 0 + p 1 * z‖ ≤ M) :
    ‖p 1‖ ≤ M := by
  have h := pairing_bound (a := fun k => k) (c := fun _ => 1) (n := 1)
    (by simp) (by intro k; simp) (by simp) p (M := M)
    (fun z hz => by simpa [Finset.sum_range_succ] using hp z hz)
  simpa [Finset.sum_range_succ] using h

end MathlibExt.Analysis.Complex.HadamardProduct

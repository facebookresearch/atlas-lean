/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevSmallCutoffs

namespace MathlibExtTest.Analysis.SobolevSmallCutoffs

open MeasureTheory Filter
open scoped ENNReal Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
open MathlibExt.Analysis.SobolevSmallCutoffs

/-- The zero function lies in `W^{1,p}(ℝⁿ)`, every weak derivative being `0`. -/
private theorem memSobolevWk_zero (n : ℕ) (p : ℝ≥0∞) : MemSobolevWk (n := n) 1 p 0 :=
  ⟨locallyIntegrable_zero, fun _ _ => ⟨0, fun _ _ _ => by simp, MemLp.zero⟩⟩

-- The hypotheses are satisfiable: `u = 0` with gradient `0` and the cutoffs `v_j = 0` in the
-- plane with `p = 2`.
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∀ᵐ x ∂volume, Tendsto (fun k => (fun _ (_ : E 2) => (0 : ℝ)) (φ k) x) atTop (𝓝 0)) ∧
    Tendsto (fun k => eLpNorm (fun x => (fun _ (_ : E 2) => (0 : ℝ)) (φ k) x • (0 : E 2)) 2
      volume) atTop (𝓝 0) :=
  small_bounded_cutoffs_sobolev_gradient (by norm_num) (by norm_num) (by norm_num)
    (memSobolevWk_zero 2 2) (fun i => ⟨fun _ _ _ => by simp, MemLp.zero⟩)
    (fun _ => memSobolevWk_zero 2 2) (fun _ => Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩)
    (by simp)

end MathlibExtTest.Analysis.SobolevSmallCutoffs

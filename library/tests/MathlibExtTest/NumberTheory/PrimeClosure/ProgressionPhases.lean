/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.ProgressionPhases

open MathlibExt.NumberTheory.PrimeClosure Filter
open scoped Topology

example (θ : ℕ → ℝ) (h : Minor atTop id θ) :
    Tendsto (fun N : ℕ => discrepancy 2 1 N (θ N) / N) atTop (𝓝 0) :=
  h.progression tendsto_id ⟨by decide, by decide, by decide⟩

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.ClosedGap

/-! # Gap bounds after simultaneous actions -/

open MathlibExt.NumberTheory.TernaryShear

example {g : Mat} {Δ ε : ℝ} (h : g ∈ frames Δ ε) (t : ℝ) (γ : Change)
    (n : IVec) (hn : n ≠ 0) : ε ≤ |value (form (move t γ g)) (embed n)| :=
  (frames_stable Δ ε h t γ).2 n hn

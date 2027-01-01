/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SignPath.Weights

open MathlibExt.GroupTheory.SignPath

example {α : MulAut G} {σ : D → D} (h : Normalizes α σ) (d : D) (i : I) :
    σ d none = d none ∧ (α (lift X)).v.2.2 i = 0 := by
  obtain ⟨a, b, e⟩ := h.plane_image 1 0
  exact ⟨h.plane_sign d, congrArg (fun v : V ↦ v.2.2 i) e⟩

example {α : MulAut G} {σ : D → D} (h : Normalizes α σ) (v : V) :
    (α (lift v)).w = 0 := congrArg G.w (pure_image h.fixed v)

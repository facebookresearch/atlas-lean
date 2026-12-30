/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IncompatibleWindowGains
import Mathlib.Tactic

open InformationTheory Set

-- A 36-sample confirmation never resolves such rivals; shortening by just one always does.
example (x y : ℕ → ℝ) : let W:=fun (f : ℕ → ℝ) n i => ∑ j∈Finset.range n,f (i+j)
    (∀ i,W y 2 i=2*W x 2 i) → (∀ i,W y 3 i=3*W x 3 i) → W x 2 0≠0 → W x 3 1≠0 →
    (∃ c>0,∀ i,W y 36 i=c*W x 36 i) ∧ ¬∃ c>0,∀ i,W y 35 i=c*W x 35 i := by
  intro W a b l r; have law:=incompatible_window_gains x y 2 3 (by norm_num) a b ⟨0,l⟩ ⟨1,r⟩
  exact ⟨(law.2 36).mpr (by decide),fun h => (by decide : ¬(2∣35 ∨ 3∣35)) ((law.2 35).mp h)⟩

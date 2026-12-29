/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.CylinderCover
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

-- At a fixed resolution the same centers work for every allowed modulus.
example {n : ℕ} {t : ℝ} (ht : t ^ 2 = n) (hp : 0 < t) (hi : Irrational t)
    (hn : ¬ OddSplit n) :
    ∃ S : Finset ℝ, ∀ p : RootDatum n, p.InBand t 2 → ∃ y ∈ S, |p.root t - y| ≤ 1/100 := by
  obtain ⟨_, _, _, h⟩ := Cylinder.exists_cover_exponent
  obtain ⟨S, _, he⟩ := h ht hp hi hn (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (1 : ℝ) ≤ 100)
  exact ⟨S, he⟩

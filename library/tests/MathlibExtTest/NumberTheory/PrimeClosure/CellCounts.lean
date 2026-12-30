/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.CellCounts

open Finset Real MathlibExt.NumberTheory.PrimeClosure

example {C Z Y H : ℝ} {N G : ℕ} (hc : Counts C) (hz : 2 ≤ Z) (hy : Z ≤ Y)
    (hh : Z ^ 9 ≤ H) (hg : (G : ℝ) ≤ N + H) :
    ((rough G Y \ rough N Y).card : ℝ) ≤ C * H / log Z := by
  refine hc.interval (s := N) (by positivity) hz hh ?_
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  obtain ⟨hf, hu⟩ := mem_rough.mp hx
  have ht : N < x := lt_of_not_ge fun he => hn (mem_rough.mpr ⟨hf, he⟩)
  exact ⟨hf.of_le (Nat.floor_mono hy), by exact_mod_cast ht,
    (Nat.cast_le.mpr hu).trans hg⟩

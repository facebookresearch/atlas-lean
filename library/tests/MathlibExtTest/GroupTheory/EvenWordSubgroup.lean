/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.EvenWordSubgroup

namespace InvolutionFreeProduct

example : (1 : InvolutionFreeProduct) ∈ evenWords :=
  (mem_evenWords_iff _).mpr ⟨[], by simp, rfl⟩

example (i : ℕ+) : letter i ∉ evenWords := by
  simp [evenWords, MonoidHom.mem_ker, parity, letter]

example (i j : ℕ+) : letter i * letter j ∈ evenWords :=
  (mem_evenWords_iff _).mpr ⟨[i, j], even_two, by simp⟩

-- A constant relabelling sends any two-letter word to the identity.
example (i j k : ℕ+) : relabel (fun _ => k) (letter i * letter j) = 1 := by
  rw [map_mul, relabel_letter, relabel_letter, letter, ← map_mul]
  rw [show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide, map_one]

example (f : ℕ+ → ℕ+) : evenWords.map (relabel f) ≤ evenWords := by
  have h := (normal_and_relabel_of_fullyInvariant (H := ⊤) (fun _ => le_top)).2 f
  simpa only [Subgroup.map_top, Subgroup.range_subtype] using h

end InvolutionFreeProduct

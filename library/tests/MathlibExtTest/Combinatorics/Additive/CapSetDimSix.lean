/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Additive.CapSetDimSix

/-!
There is a 112-point progression-free subset of `𝔽₃⁶`, and every 113-point subset contains a
nonconstant three-term arithmetic progression.
-/

namespace MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted

-- The maximum is attained.
example : ∃ s : Finset (Fin 6 → ZMod 3), s.card = 112 ∧ ThreeAPFree (s : Set (Fin 6 → ZMod 3)) := by
  obtain ⟨s, _, hc, hs⟩ := addRothNumber_spec (Finset.univ : Finset (Fin 6 → ZMod 3))
  exact ⟨s, hc.trans capSet_dim_six, hs⟩

-- One more point forces a nonconstant progression.
example (s : Finset (Fin 6 → ZMod 3)) (hc : s.card = 113) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a + c = b + b ∧ a ≠ b := by
  by_contra! h
  have hf : ThreeAPFree (s : Set (Fin 6 → ZMod 3)) := fun _ ha _ hb _ hc he => h _ ha _ hb _ hc he
  have hle := (hf.le_addRothNumber (Finset.subset_univ s)).trans capSet_dim_six.le
  omega

end MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted

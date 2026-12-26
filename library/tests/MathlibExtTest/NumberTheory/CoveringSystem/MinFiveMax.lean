/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CoveringSystem.MinFiveMax

/-! # The last excluded upper endpoint for minimum modulus five -/

namespace MathlibExtTest.CoveringSystem.MinFiveMax

example (C : Finset (ℤ × ℕ)) (hd : Set.InjOn Prod.snd (C : Set (ℤ × ℕ)))
    (h5 : 5 ∈ C.image Prod.snd) (hb : ∀ d ∈ C.image Prod.snd, 5 ≤ d ∧ d ≤ 107) :
    ¬Int.IsCoveringSystem C := by
  intro hc
  have h (c) (h : c ∈ C) := hb c.2 (Finset.mem_image_of_mem Prod.snd h)
  obtain ⟨c, hmem, hlarge⟩ := MetaMathlibExt.exists_modulus_ge_108_of_distinct_covering_min_five
    C hc hd (fun c hmem => (h c hmem).1) (Finset.mem_image.mp h5)
  exact (h c hmem).2.not_gt hlarge

end MathlibExtTest.CoveringSystem.MinFiveMax

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.FiniteStateConjugacy.Shear

open Cslib.FiniteStateConjugacy

-- With no prescribed second translations, only the zero displacement is possible.
example (r : Vec Bool) (g : Perm Bool) (hg : g ∈ groupOf ∅)
    (he : g * affine 1 0 0 * g⁻¹ = affine 1 r 0) : r = 0 := by
  have h := (shear_iff ∅ r).mp ⟨g, hg, he⟩
  exact h ⊥ (by simp) (by simp)

-- One prescribed vector already gives a conjugator for every translated copy.
example (p : Point) (r : Vec Bool) :
    ∃ g ∈ groupOf {r}, g * affine 1 0 0 * g⁻¹ = affine 1 (push (slide p) r) 0 :=
  (shear_iff _ _).mpr (slide_mem p (mem_generated (Finset.mem_singleton_self _)))

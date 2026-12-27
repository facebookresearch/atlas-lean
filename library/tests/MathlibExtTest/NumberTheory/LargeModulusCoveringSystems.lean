/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.LargeModulusCoveringSystems

/-!
# A bounded modulus in indexed covering systems

Every covering by an injective finite list of moduli has a modulus below a uniform bound.
Allowing repetitions gives coverings with arbitrarily large common modulus.
-/

namespace MathlibExtTest.NumberTheory.LargeModulusCoveringSystems

open MathlibExt.NumberTheory.LargeModulusCoveringSystemsWanted

example : ∃ N : ℕ, ∀ (k : ℕ) (m : Fin k → ℕ) (a : Fin k → ℤ),
    Function.Injective m → (∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (m i : ℤ)]) →
    ∃ i, m i < N := by
  by_contra! h
  apply conjecture_refuted
  intro N
  obtain ⟨k, m, a, hinj, hcov, hlarge⟩ := h N
  refine ⟨Int.indexedCoveringClasses m a,
    (Int.indexedCoveringClasses_isCoveringSystem_iff m a).mpr hcov, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact hlarge i
  · intro c hc d hd he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    rw [hinj (show m i = m j from he)]

-- Taking all residues of the same modulus shows why injectivity matters.
example (m : ℕ) (hm : 2 ≤ m) :
    Int.IsCoveringSystem (Int.indexedCoveringClasses (fun _ : Fin m => m)
      (fun i => (i.val : ℤ))) := by
  apply (Int.indexedCoveringClasses_isCoveringSystem_iff _ _).mpr
  intro z
  have hm' : (0 : ℤ) < m := by omega
  have h0 := Int.emod_nonneg z hm'.ne'
  have h1 := Int.emod_lt_of_pos z hm'
  refine ⟨⟨(z % (m : ℤ)).toNat, by omega⟩, ?_⟩
  change z % (m : ℤ) = ((z % (m : ℤ)).toNat : ℤ) % (m : ℤ)
  rw [Int.toNat_of_nonneg h0, Int.emod_emod]

end MathlibExtTest.NumberTheory.LargeModulusCoveringSystems

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProductThreeConjugacyClassesAlternatingKourovka20Problem23

namespace MathlibExt.GroupTheory.ProductThreeConjugacyClassesAlternatingKourovka20Problem23Wanted

example : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A B C : ConjClasses (alternatingGroup (Fin n)),
      (Nat.card (alternatingGroup (Fin n)) : ℝ) ^ δ ≤ Nat.card A.carrier →
      (Nat.card (alternatingGroup (Fin n)) : ℝ) ^ δ ≤ Nat.card B.carrier →
      (Nat.card (alternatingGroup (Fin n)) : ℝ) ^ δ ≤ Nat.card C.carrier →
      ∀ π : alternatingGroup (Fin n),
        ∃ x ∈ A.carrier, ∃ y ∈ B.carrier, ∃ z ∈ C.carrier, x * y * z = π := by
  obtain ⟨δ, hd, hd', N, h⟩ := productOfThreeLargeClassesIsAlternatingGroup_holds
  refine ⟨δ, hd, hd', N, ?_⟩
  intro n hn A B C ha hb hc π
  have hm := (h n hn A B C ha hb hc).ge (Set.mem_univ π)
  obtain ⟨p, hp, z, hz, he⟩ := Set.mem_mul.mp hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hp
  exact ⟨x, hx, y, hy, z, hz, he⟩

end MathlibExt.GroupTheory.ProductThreeConjugacyClassesAlternatingKourovka20Problem23Wanted

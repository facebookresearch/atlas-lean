/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.OuterAutomorphismsRankTwo

/-!
# Tests for the outer automorphism group of the free group of rank two

The isomorphism onto `GL₂(ℤ)` gives automorphisms with a prescribed action on the abelianization.
It shows that an automorphism acting trivially there is trivial in `Out(F₂)`, and that `Out(F₂)` is
not commutative.
-/

open MathlibExt.GroupTheory.OutFreeGroupShared (OutFreeGroup)
open FreeGroup (of)
open Matrix Multiplicative

namespace MathlibExtTest.GroupTheory.FreeGroup.OuterAutomorphismsRankTwo

-- Every invertible integer matrix is realised by an automorphism.
example (A : GL (Fin 2) ℤ) : ∃ φ : MulAut (FreeGroup (Fin 2)), ∀ j,
    Group.Abelianization.of (φ (of j)) =
      Group.Abelianization.of (of 0 ^ A 0 j * of 1 ^ A 1 j) := by
  obtain ⟨e, he⟩ := FreeGroup.exists_outFreeGroup_two_mulEquiv_GL
  obtain ⟨φ, hφ⟩ := QuotientGroup.mk_surjective (e.symm A)
  exact ⟨φ, fun j => by simpa [hφ] using he φ j⟩

-- An automorphism that acts trivially on the abelianization is trivial in the outer group.
example (φ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ x, Group.Abelianization.of (φ x) = Group.Abelianization.of x) :
    (QuotientGroup.mk φ : OutFreeGroup 2) = 1 := by
  obtain ⟨e, he⟩ := FreeGroup.exists_outFreeGroup_two_mulEquiv_GL
  apply e.map_eq_one_iff.mp
  ext i j
  let χ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun k => ofAdd (if i = k then 1 else 0)
  have hj := congrArg (fun z => (Group.Abelianization.lift χ z).toAdd)
    ((h (of j)).symm.trans (he φ j))
  fin_cases i <;> fin_cases j <;> simpa [χ, eq_comm] using hj

-- The outer automorphism group is not commutative.
example : ¬ ∀ a b : OutFreeGroup 2, a * b = b * a := by
  obtain ⟨e, -⟩ := FreeGroup.exists_outFreeGroup_two_mulEquiv_GL
  let A : GL (Fin 2) ℤ := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩
  let B : GL (Fin 2) ℤ := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by decide, by decide⟩
  intro h
  have hAB : A * B = B * A := e.symm.injective (by simpa using h (e.symm A) (e.symm B))
  exact absurd (congrArg Units.val hAB) (by decide)

end MathlibExtTest.GroupTheory.FreeGroup.OuterAutomorphismsRankTwo

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.UniqueProductPresentationPolycyclicKourovka13Problem11

open MathlibExt.GroupTheory.UniqueProductPresentationPolycyclicKourovka13Problem11Wanted
open MathlibExt.GroupTheory.GroupClassesShared (IsAlmostPolycyclic)
open Multiplicative

-- A one-element presentation uses all integer exponents, including negative ones.
example : HasUniqueProductPresentation (Multiplicative ℤ) := by
  refine ⟨1, fun _ => ofAdd 1, ?_⟩
  have h : Function.Bijective fun k : Fin 1 → ℤ => ofAdd (k 0) := by
    constructor
    · intro a b he
      funext i
      rw [Subsingleton.elim i 0]
      exact ofAdd.injective he
    · exact fun x => ⟨fun _ => x.toAdd, rfl⟩
  simpa [List.ofFn_succ, ← ofAdd_zsmul] using h

-- The public refutation supplies all three properties for the same group.
example : ∃ (G : Type) (_ : Group G), (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
    HasUniqueProductPresentation G ∧ ¬ IsAlmostPolycyclic G := by
  by_contra h
  apply torsionFreeUniqueProductAlmostPolycyclic_refuted
  intro G inst ht hu
  by_contra hp
  exact h ⟨G, inst, ht, hu, hp⟩

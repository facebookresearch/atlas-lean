/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BaerSuzukiPeriodicTwo
import Mathlib.Tactic.Push

namespace MathlibExt.GroupTheory.BaerSuzukiPeriodicBinaryFiniteKourovka11Problem11Wanted

open Subgroup

/-- The refutation gives a group and an element as its docstring describes them. -/
example : ∃ (G : Type) (_ : Group G) (a : G), (∀ g : G, IsOfFinOrder g) ∧
    (∀ x y : G, IsConj a x → IsConj a y →
      (closure {x, y} : Set G).Finite ∧ IsPGroup 2 (closure {x, y})) ∧
    ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → a ∉ N := by
  have h := baerSuzukiPeriodicTwo_refuted
  rw [baerSuzukiPeriodicTwo] at h
  push Not at h
  obtain ⟨G, _, hG, a, ha, hN⟩ := h
  exact ⟨G, _, a, hG, ha, hN⟩

/-- The conclusion of the property holds in a commutative group, so a counterexample is not
commutative. -/
example (G : Type) [CommGroup G] (a : G)
    (h : ∀ x y : G, IsConj a x → IsConj a y →
      (closure {x, y} : Set G).Finite ∧ IsPGroup 2 (closure {x, y})) :
    ∃ N : Subgroup G, N.Normal ∧ IsPGroup 2 N ∧ a ∈ N :=
  ⟨closure {a, a}, inferInstance, (h a a (IsConj.refl a) (IsConj.refl a)).2,
    subset_closure (Set.mem_insert a _)⟩

end MathlibExt.GroupTheory.BaerSuzukiPeriodicBinaryFiniteKourovka11Problem11Wanted

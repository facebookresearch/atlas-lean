/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Datalog.SuccessorStructure

/-!
# Tests for successor structures

The natural numbers with the successor relation and `N` true at `0` form a successor structure, a
one-element structure with an empty successor relation is one, and in every successor structure
`N` holds at exactly one element.
-/

open Cslib.Databases.Datalog

namespace SuccessorStructureTest

-- The natural numbers, with `S x y` meaning `y = x + 1` and `N` true exactly at `0`.
example : IsSuccessorStructure (fun x y : ℕ => y = x + 1) (fun x => x = 0) :=
  (isSuccessorStructure_iff _ _).mpr <| Or.inr
    ⟨Equiv.refl ℕ, fun x y => ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, hx, hy⟩ => by simp_all⟩,
      fun _ => Iff.rfl⟩

-- A one-element structure with an empty successor relation and `N` true everywhere.
example : IsSuccessorStructure (fun _ _ : Unit => False) (fun _ => True) :=
  (isSuccessorStructure_iff _ _).mpr <| Or.inl
    ⟨0, Equiv.ofUnique (Fin 1) Unit, fun _ _ => ⟨False.elim, fun ⟨i, _⟩ => i.elim0⟩,
      fun _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩⟩

-- In every successor structure, `N` holds at exactly one element.
example {B : Type*} (S : B → B → Prop) (N : B → Prop) (h : IsSuccessorStructure S N) :
    ∃! x, N x := by
  rcases (isSuccessorStructure_iff S N).mp h with ⟨n, b, -, hN⟩ | ⟨b, -, hN⟩
  · exact ⟨b 0, (hN _).mpr rfl, fun y hy => (hN y).mp hy⟩
  · exact ⟨b 0, (hN _).mpr rfl, fun y hy => (hN y).mp hy⟩

end SuccessorStructureTest

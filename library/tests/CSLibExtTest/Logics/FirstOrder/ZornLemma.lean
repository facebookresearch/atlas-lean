/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.Consistency
import CSLibExt.Logics.FirstOrder.ZornLemma

/-! # Checks for the set-theoretic sentence expressing Zorn's lemma -/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

-- The sentence can be adjoined to ZF and used in an object-theory derivation.
example : Provable (insert zornLemmaSentence ZFTheory) zornLemmaSentence :=
  Provable.of_mem (Set.mem_insert _ _)

section EmptyMembership

local instance emptyMembership : Language.graph.Structure Bool where
  RelMap | .adj => fun _ ↦ False

-- Every carrier is empty. The empty chain still requires a bound in the carrier,
-- so the premise fails, even though the partial order conditions hold vacuously.
example : Bool ⊨ zornLemmaSentence := by
  apply realize_zornLemmaSentence.mpr
  dsimp only
  intro A R _ _ _ _ hbound
  obtain ⟨_, hmem, _⟩ := hbound A (fun _ hx ↦ hx) (fun _ _ hx ↦ False.elim hx)
  exact False.elim hmem

end EmptyMembership

local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]

-- If each object has at most one member, the whole carrier is a chain. Its upper
-- bound is maximal by antisymmetry, without an assumption that the carrier is inhabited.
example {M : Type*} [Language.graph.Structure M]
    (h : ∀ A x y : M, x ∈ₛ A → y ∈ₛ A → x = y) : M ⊨ zornLemmaSentence := by
  apply realize_zornLemmaSentence.mpr
  dsimp only
  intro A R _ hrefl hanti _ hbound
  obtain ⟨b, hb, hub⟩ := hbound A (fun _ hx ↦ hx) (by
    intro x y hx hy
    rw [h A x y hx hy]
    exact Or.inl (hrefl y hy))
  exact ⟨b, hb, fun y hy hby ↦ hanti y b hy hb (hub y hy) hby⟩

end Cslib.Logic.FOL

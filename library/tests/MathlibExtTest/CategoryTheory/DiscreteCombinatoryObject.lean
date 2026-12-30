/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DiscreteCombinatoryObject

/-!
# Tests for discrete combinatory objects

The DCO of all partial functions on a type, the realizer order in it, and the terminal DCO, the
product of two DCOs, the identity and the diagonal, through the public API.
-/

open CategoryTheory CategoryTheory.DiscreteCombinatoryObject

/-- The DCO of all partial functions on a type. -/
def full (A : Type) : DiscreteCombinatoryObject A where
  funs := Set.univ
  id_mem := trivial
  exists_comp_le α _ β _ := ⟨β.comp α, trivial, fun _ => le_rfl⟩

/-- A realizer given by a function: if `ψ = h ∘ φ`, then `φ ≤ ψ` in the DCO of all partial
functions. -/
theorem full_famLE {A I : Type} {φ ψ : I → A} (h : A → A) (hψ : ∀ i, ψ i = h (φ i)) :
    (full A).FamLE φ ψ :=
  (famLE_iff _ _ _).2 ⟨(h : A →. A), trivial, by
    rw [← PFun.coe_comp]
    congr 1
    funext i
    exact (hψ i).symm⟩

/-- The identity is a morphism of the DCO of all partial functions. -/
example (A : Type) : IsMorphism (full A) (full A) id :=
  isMorphism_id _

/-- The diagonal is a morphism into the product of the DCO of all partial functions with itself. -/
example (A : Type) : IsMorphism (full A) (prod (full A) (full A)) (fun a => (a, a)) :=
  isMorphism_diag _

/-- The product of two identity partial functions belongs to the product DCO. -/
example (A B : Type) : (PFun.id A).prodMap (PFun.id B) ∈ (prod (full A) (full B)).funs :=
  (mem_prod_funs _ _ _).2 ⟨_, trivial, _, trivial, rfl⟩

/-- The identity belongs to the terminal DCO. -/
example : PFun.id PUnit ∈ terminal.{0}.funs :=
  (mem_terminal_funs _).2 rfl

/-- In the DCO of all partial functions, a function lies below its composite with any function. -/
example {A I : Type} (φ : I → A) (h : A → A) : (full A).FamLE φ (h ∘ φ) :=
  full_famLE h fun _ => rfl

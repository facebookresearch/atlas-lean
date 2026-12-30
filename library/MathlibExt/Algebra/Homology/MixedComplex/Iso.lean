/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.Basic

/-!
# Isomorphisms of mixed complexes from their underlying complexes

An isomorphism of the underlying chain complexes that commutes with the mixed
operator determines an isomorphism of mixed complexes. The hom and inverse retain
both underlying chain maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category HomologicalComplex

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A chain isomorphism commuting with the mixed operators induces an isomorphism
of mixed complexes, with the same underlying forward and inverse chain maps. -/
def isoOfUnderlying {M N : MixedComplex C} (e : M.underlying ≅ N.underlying)
    (h : ∀ n : ℕ, e.hom.f n ≫ N.B n = M.B n ≫ e.hom.f (n + 1)) : M ≅ N where
  hom := { underlying := e.hom, comm_B' := h }
  inv :=
    { underlying := e.inv
      comm_B' n := by
        have hl : e.inv.f n ≫ e.hom.f n = 𝟙 _ := by
          simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
            congrArg (fun f => f.f n) e.inv_hom_id
        have hr : e.hom.f (n + 1) ≫ e.inv.f (n + 1) = 𝟙 _ := by
          simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
            congrArg (fun f => f.f (n + 1)) e.hom_inv_id
        calc
          e.inv.f n ≫ M.B n =
              e.inv.f n ≫ M.B n ≫ (e.hom.f (n + 1) ≫ e.inv.f (n + 1)) := by rw [hr]; simp
          _ = e.inv.f n ≫ (e.hom.f n ≫ N.B n) ≫ e.inv.f (n + 1) := by rw [h]; simp [assoc]
          _ = N.B n ≫ e.inv.f (n + 1) := by
              simp only [← assoc, hl, id_comp] }
  hom_inv_id := by apply MixedComplex.hom_ext; exact e.hom_inv_id
  inv_hom_id := by apply MixedComplex.hom_ext; exact e.inv_hom_id

@[simp] theorem isoOfUnderlying_hom_underlying {M N : MixedComplex C}
    (e : M.underlying ≅ N.underlying)
    (h : ∀ n : ℕ, e.hom.f n ≫ N.B n = M.B n ≫ e.hom.f (n + 1)) :
    (isoOfUnderlying e h).hom.underlying = e.hom := rfl

@[simp] theorem isoOfUnderlying_inv_underlying {M N : MixedComplex C}
    (e : M.underlying ≅ N.underlying)
    (h : ∀ n : ℕ, e.hom.f n ≫ N.B n = M.B n ≫ e.hom.f (n + 1)) :
    (isoOfUnderlying e h).inv.underlying = e.inv := rfl

end MixedComplex

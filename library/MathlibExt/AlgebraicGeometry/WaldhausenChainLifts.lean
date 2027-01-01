/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenObjectFlags

/-!
# Exact flags with a family of flags isomorphic to their image

Let `F` be an exact functor between abelian categories which sends the objects of `P` to objects of
`Q`. The simplicial set of exact flags with objects in `P` and, for every vertex, an exact flag with
objects in `Q` isomorphic to their image under `F` has the homotopy type of the simplicial set of
exact flags with objects in `P`, after realization.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorMix Opposite Simplicial
open MathlibExt.ArtinRees MonoidalCategory CartesianMonoidalCategory

universe u v

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hF : ∀ x, P x → Q (F.obj x))

/-- An exact flag with objects in `P` and, for every vertex, an exact flag with objects in `Q` with
an isomorphism to it from the image of the first flag under `F`. -/
structure ChainLift (k : SimplexCategory) where
  /-- The flag. -/
  flag : SLevel P k.len
  /-- The family. -/
  obj : Fin (k.len + 1) → Core (SLevel Q k.len)
  /-- The isomorphisms. -/
  iso : ∀ j, Core.mk ((mapLevel P Q F hF k.len).obj flag) ⟶ obj j

variable {P Q F hF}

/-- The restriction along a simplicial operator of an exact flag with a family of flags isomorphic
to its image. -/
def ChainLift.res {k l : SimplexCategory} (s : ChainLift P Q F hF k) (θ : l ⟶ k) :
    ChainLift P Q F hF l where
  flag := (restrictFunctor P θ.toOrderHom).obj s.flag
  obj j := (restrictFunctor Q θ.toOrderHom).core.obj (s.obj (θ j))
  iso j := (restrictFunctor Q θ.toOrderHom).core.map (s.iso (θ j))

/-- Let `F` be an exact functor which sends the objects of `P` to objects of `Q`. Two exact flags
with families of flags isomorphic to their images under `F` are equal if the flags are equal, the
members of the families are equal, and the isomorphisms agree along these equalities. -/
lemma ChainLift.ext_iso {k : SimplexCategory} {s t : ChainLift P Q F hF k} (h : s.flag = t.flag)
    (hobj : ∀ j, s.obj j = t.obj j)
    (hiso : ∀ j, s.iso j ≫ eqToHom (hobj j) = eqToHom (by rw [h]) ≫ t.iso j) : s = t := by
  obtain ⟨A, V, θ⟩ := s
  obtain ⟨A', V', θ'⟩ := t
  dsimp only at h
  subst h
  obtain rfl : V = V' := funext hobj
  congr 1
  funext j
  simpa using hiso j

variable (P Q F hF)

/-- The simplicial set of exact flags with objects in `P` and, for every vertex, an exact flag with
objects in `Q` with an isomorphism to it from the image of the first flag under `F`. -/
def chainLifts : SSet.{max u v} where
  obj k := ChainLift P Q F hF k.unop
  map θ := ↾fun s => s.res θ.unop
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl
  map_comp _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl

/-- The map from `chainLifts P Q F hF` to the simplicial set of exact flags with objects in `P`
which forgets the family of flags. -/
def chainLiftsFlag : chainLifts P Q F hF ⟶ flagObjects P where
  app _ := ↾fun s => s.flag
  naturality _ _ _ := rfl

variable {P Q F hF} in
/-- The chain of isomorphisms between the members of a family of flags isomorphic to the image of
the same flag. -/
def ChainLift.chain {k : SimplexCategory} (s : ChainLift P Q F hF k) :
    Fin (k.len + 1) ⥤ Core (SLevel Q k.len) where
  obj j := s.obj j
  map {i j} _ := Groupoid.inv (s.iso i) ≫ s.iso j
  map_id j := Groupoid.inv_comp _
  map_comp {i j l} _ _ := by
    rw [Category.assoc, ← Category.assoc (s.iso j), Groupoid.comp_inv, Category.id_comp]

/-- The map from `chainLifts P Q F hF` to the diagonal of the S-construction for `Q`, sending an
exact flag with a family of flags isomorphic to its image to the chain of isomorphisms between the
members of the family. -/
def chainLiftsChain : chainLifts P Q F hF ⟶ diagonal Q where
  app _ := ↾fun s => s.chain
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl

/-- The constant family. -/
private def constLift : flagObjects P ⟶ chainLifts P Q F hF where
  app k := ↾fun (A : SLevel P k.unop.len) =>
    { flag := A
      obj := fun _ => Core.mk ((mapLevel P Q F hF k.unop.len).obj A)
      iso := fun _ => 𝟙 _ }
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl

private lemma constLift_flag : constLift P Q F hF ≫ chainLiftsFlag P Q F hF = 𝟙 _ := rfl

/-- The homotopy from the identity to the constant families. -/
private def constLiftHomotopy : chainLifts P Q F hF ⊗ Δ[1] ⟶ chainLifts P Q F hF where
  app k := ↾fun (x : ChainLift P Q F hF k.unop × (Δ[1] : SSet).obj k) =>
    { flag := x.1.flag
      obj := fun j => pick ((SSet.stdSimplex.objEquiv x.2).toOrderHom j) (x.1.obj j)
        (Core.mk ((mapLevel P Q F hF k.unop.len).obj x.1.flag))
      iso := fun j => pickTo _ (x.1.iso j) }
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _
      fun (x : ChainLift P Q F hF k.unop × (Δ[1] : SSet).obj k) => ?_
    have h (j : Fin (l.unop.len + 1)) := pickTo_map (restrictFunctor Q θ.unop.toOrderHom).core
      ((SSet.stdSimplex.objEquiv x.2).toOrderHom (θ.unop j)) (x.1.iso (θ.unop j))
    symm
    refine ChainLift.ext_iso rfl (fun j => (h j).choose) fun j => ?_
    exact (h j).choose_spec.trans (Category.id_comp _).symm

/-- The map from `chainLifts P Q F hF` to the simplicial set of exact flags with objects in `P`
which forgets the family of flags realizes to a homotopy equivalence. -/
lemma realizationEquiv_chainLiftsFlag : SSet.RealizationEquiv (chainLiftsFlag P Q F hF) := by
  have h : SSet.RealizationEquiv (constLift P Q F hF) :=
    SSet.realizationEquiv_of_homotopy _ (chainLiftsFlag P Q F hF) rfl
      (constLiftHomotopy P Q F hF) rfl rfl
  exact h.of_comp_left (by rw [constLift_flag]; exact .of_isIso _)

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

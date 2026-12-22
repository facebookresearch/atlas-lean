/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.KleisliBaseChange
public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Kleisli operations as maps of free algebras

For a monad on an arbitrary category, a Kleisli arrow `X ⟶ T Y` determines a unique
algebra morphism from the free algebra on `X` to the free algebra on `Y`. The resulting
functor is full and faithful. Its essential image is the replete full subcategory of
algebras isomorphic to free algebras.

Strong base change intertwines this embedding with the lifted algebra functor. The
comparison is natural in compatible carrier transformations and respects identity and
composition of base changes. The construction uses Mathlib's free-forgetful adjunction
and Kleisli category.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C]

/-- Send `X` to the free algebra `(T.obj X.of, T.μ.app X.of)` and a Kleisli arrow `f : X ⟶ Y`
to the algebra morphism with carrier `T.map f.of ≫ T.μ.app Y.of`. -/
def kleisliToFreeAlgebra (T : Monad C) : Kleisli T ⥤ T.Algebra where
  obj X := T.free.obj X.of
  map {X Y} f :=
    { f := T.map f.of ≫ T.μ.app Y.of
      h := by
        change T.map (T.map f.of ≫ T.μ.app Y.of) ≫ T.μ.app Y.of =
          T.μ.app X.of ≫ (T.map f.of ≫ T.μ.app Y.of)
        rw [Functor.map_comp]
        slice_lhs 2 3 => exact T.assoc Y.of
        exact T.μ.naturality_assoc f.of (T.μ.app Y.of) }
  map_id X := by
    apply Algebra.Hom.ext
    change T.map (T.η.app X.of) ≫ T.μ.app X.of = 𝟙 _
    exact T.right_unit X.of
  map_comp {X Y Z} f g := by
    apply Algebra.Hom.ext
    change (Kleisli.Adjunction.fromKleisli T).map (f ≫ g) =
      (Kleisli.Adjunction.fromKleisli T).map f ≫
        (Kleisli.Adjunction.fromKleisli T).map g
    exact (Kleisli.Adjunction.fromKleisli T).map_comp f g

/-- The carrier of the free algebra on a Kleisli object `X` is `T.obj X.of`. -/
@[simp]
theorem kleisliToFreeAlgebra_obj_A (T : Monad C) (X : Kleisli T) :
    ((kleisliToFreeAlgebra T).obj X).A = T.obj X.of :=
  rfl

/-- The carrier map induced by a Kleisli arrow `f : X ⟶ Y` is
`T.map f.of ≫ T.μ.app Y.of`. -/
@[simp]
theorem kleisliToFreeAlgebra_map_f (T : Monad C)
    {X Y : Kleisli T} (f : X ⟶ Y) :
    ((kleisliToFreeAlgebra T).map f).f = T.map f.of ≫ T.μ.app Y.of :=
  rfl

/-- The induced algebra morphism is the transpose under the free-forgetful adjunction. -/
theorem kleisliToFreeAlgebra_map_eq_homEquiv (T : Monad C)
    {X Y : Kleisli T} (f : X ⟶ Y) :
    (kleisliToFreeAlgebra T).map f =
      (T.adj.homEquiv X.of (T.free.obj Y.of)).symm f.of := by
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Forgetting the algebra structure recovers the right adjoint of the Kleisli adjunction. -/
@[simp]
theorem kleisliToFreeAlgebra_comp_forget (T : Monad C) :
    kleisliToFreeAlgebra T ⋙ T.forget = Kleisli.Adjunction.fromKleisli T :=
  rfl

/-- The free-forgetful adjunction recovers a Kleisli arrow from its induced algebra map. -/
instance kleisliToFreeAlgebra_faithful (T : Monad C) :
    (kleisliToFreeAlgebra T).Faithful where
  map_injective {X Y} f g h := by
    apply Kleisli.hom_ext
    exact (T.adj.homEquiv X.of (T.free.obj Y.of)).symm.injective
      ((kleisliToFreeAlgebra_map_eq_homEquiv T f).symm.trans
        (h.trans (kleisliToFreeAlgebra_map_eq_homEquiv T g)))

/-- Every morphism between chosen free algebras comes from a Kleisli arrow. -/
instance kleisliToFreeAlgebra_full (T : Monad C) :
    (kleisliToFreeAlgebra T).Full where
  map_surjective {X Y} f := by
    refine ⟨⟨(T.adj.homEquiv X.of (T.free.obj Y.of)) f⟩, ?_⟩
    exact (kleisliToFreeAlgebra_map_eq_homEquiv T _).trans
      ((T.adj.homEquiv X.of (T.free.obj Y.of)).symm_apply_apply f)

namespace StrongEMBaseChange

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {T : Monad C} {S : Monad D} {F : C ⥤ D}

/-- Compare the transported Kleisli-to-free-algebra embeddings. Its carrier component at `X`
is the inherited monad comparison `M.comparison.app X.of`. -/
def kleisliToFreeAlgebraIso (M : StrongEMBaseChange T S F) :
    M.kleisliFunctor ⋙ kleisliToFreeAlgebra S ≅
      kleisliToFreeAlgebra T ⋙ M.lift :=
  NatIso.ofComponents (fun X ↦ M.freeIso.app X.of) (by
    intro X Y f
    apply Algebra.Hom.ext
    change
      (Kleisli.Adjunction.fromKleisli S).map (M.kleisliFunctor.map f) ≫
          M.fromKleisliIso.hom.app Y =
        M.fromKleisliIso.hom.app X ≫
          F.map ((Kleisli.Adjunction.fromKleisli T).map f)
    exact M.fromKleisliIso.hom.naturality f)

/-- The forward free-algebra comparison has carrier `M.comparisonIso.hom.app X.of`. -/
@[simp]
theorem kleisliToFreeAlgebraIso_hom_f (M : StrongEMBaseChange T S F)
    (X : Kleisli T) :
    (M.kleisliToFreeAlgebraIso.hom.app X).f =
      M.comparisonIso.hom.app X.of :=
  rfl

/-- The inverse free-algebra comparison has carrier `M.comparisonIso.inv.app X.of`. -/
@[simp]
theorem kleisliToFreeAlgebraIso_inv_f (M : StrongEMBaseChange T S F)
    (X : Kleisli T) :
    (M.kleisliToFreeAlgebraIso.inv.app X).f =
      M.comparisonIso.inv.app X.of :=
  rfl

variable {F₁ F₂ : C ⥤ D}

/-- The free-algebra comparison is natural in compatible 2-cells of strong base changes.  Thus
the identification of Kleisli operations with maps of free models respects changes of
substitution, not only individual substitution functors. -/
theorem kleisliToFreeAlgebraIso_naturality
    (M : StrongEMBaseChange T S F₁) (N : StrongEMBaseChange T S F₂)
    (α : EMBaseChange.TwoCell M.toEMBaseChange N.toEMBaseChange) :
    Functor.whiskerRight (kleisliNatTrans M N α) (kleisliToFreeAlgebra S) ≫
        N.kleisliToFreeAlgebraIso.hom =
      M.kleisliToFreeAlgebraIso.hom ≫
        (kleisliToFreeAlgebra T).whiskerLeft α.lift := by
  ext X
  simp only [Functor.comp_obj, kleisliToFreeAlgebra_obj_A, kleisliFunctor_obj_of,
    NatTrans.comp_app, Functor.whiskerRight_app, Algebra.comp_f,
    kleisliToFreeAlgebra_map_f, kleisliNatTrans_app_of, Functor.map_comp,
    Category.assoc, Monad.right_unit, Category.comp_id, kleisliToFreeAlgebraIso_hom_f]
  exact α.compatibility_app X.of

/-- The free-algebra comparison for identity base change agrees with the identity constraints
of Kleisli and Eilenberg--Moore semantics. -/
theorem kleisliToFreeAlgebraIso_id (T : Monad C) :
    (StrongEMBaseChange.id T).kleisliToFreeAlgebraIso.hom ≫
        Functor.whiskerLeft (kleisliToFreeAlgebra T)
          (StrongEMBaseChange.liftIdIso T).hom =
      Functor.whiskerRight (StrongEMBaseChange.kleisliFunctorIdIso T).hom
        (kleisliToFreeAlgebra T) := by
  ext X
  change (𝟙 (T.obj X.of) ≫ 𝟙 (T.obj X.of)) = T.map (T.η.app X.of) ≫ T.μ.app X.of
  exact (Category.id_comp (𝟙 (T.obj X.of))).trans (T.right_unit X.of).symm

universe v₃ u₃

variable {E : Type u₃} [Category.{v₃} E]
variable {U : Monad E} {Q : D ⥤ E}

/-- The free-algebra comparison respects horizontal composition of strong base changes. -/
theorem kleisliToFreeAlgebraIso_comp
    (M : StrongEMBaseChange T S F) (N : StrongEMBaseChange S U Q) :
    (M.comp N).kleisliToFreeAlgebraIso.hom ≫
        Functor.whiskerLeft (kleisliToFreeAlgebra T)
          (M.liftCompIso N).hom =
      Functor.whiskerRight (M.kleisliFunctorCompIso N).hom
          (kleisliToFreeAlgebra U) ≫
        Functor.whiskerLeft M.kleisliFunctor
          N.kleisliToFreeAlgebraIso.hom ≫
        Functor.whiskerRight M.kleisliToFreeAlgebraIso.hom N.lift := by
  ext X
  change
    (N.comparisonIso.hom.app (F.obj X.of) ≫ Q.map (M.comparisonIso.hom.app X.of)) ≫ 𝟙 _ =
      (U.map (U.η.app (Q.obj (F.obj X.of))) ≫ U.μ.app (Q.obj (F.obj X.of))) ≫
        N.comparisonIso.hom.app (F.obj X.of) ≫ Q.map (M.comparisonIso.hom.app X.of)
  let k := N.comparisonIso.hom.app (F.obj X.of) ≫ Q.map (M.comparisonIso.hom.app X.of)
  exact (Category.comp_id k).trans
    ((congrArg (fun a => a ≫ k) (U.right_unit (Q.obj (F.obj X.of)))).trans
      (Category.id_comp k)).symm

end StrongEMBaseChange

end CategoryTheory.Monad

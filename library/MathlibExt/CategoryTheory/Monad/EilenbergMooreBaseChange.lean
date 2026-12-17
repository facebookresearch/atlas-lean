/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Eilenberg--Moore base change

A natural comparison `S F ⟶ F T` compatible with the monad units and multiplications
transports `T`-algebras to `S`-algebras along `F`. Compatible transformations of carrier
functors induce transformations of the lifted functors. If the unit and counit of a
carrier adjunction are compatible transformations, that adjunction lifts as well.

An invertible comparison additionally transports free algebras by a natural isomorphism.
All categories have independent object and morphism universes. No limit, closedness,
or monadicity hypothesis is used.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

namespace Monad

variable (T : Monad C) (S : Monad D) (F : C ⥤ D)

/-- For monads `T` on `C` and `S` on `D` and a carrier functor `F : C ⥤ D`, a natural
comparison `λ : F ⋙ S ⟶ T ⋙ F` between functors `C ⥤ D`, satisfying for every `X : C`:

$$\eta^S_{FX} \gg \lambda_X = F(\eta^T_X),$$

$$\mu^S_{FX} \gg \lambda_X = S(\lambda_X) \gg \lambda_{TX} \gg F(\mu^T_X).$$

These are the unit and multiplication axioms for the monad comparison. -/
structure EMBaseChange where
  /-- The natural comparison between the composites `F ⋙ S` and `T ⋙ F`, both functors
  from `C` to `D`. -/
  comparison : F ⋙ S.toFunctor ⟶ T.toFunctor ⋙ F
  /-- Compatibility with the monad units. -/
  unit_app : ∀ X,
    S.η.app (F.obj X) ≫ comparison.app X = F.map (T.η.app X)
  /-- Compatibility with the monad multiplications. -/
  multiplication_app : ∀ X,
    S.μ.app (F.obj X) ≫ comparison.app X =
      S.map (comparison.app X) ≫ comparison.app (T.obj X) ≫ F.map (T.μ.app X)

namespace EMBaseChange

variable {T S F}

/-- Transport a `T`-algebra `(A, a)` to the `S`-algebra
`(F.obj A, M.comparison.app A ≫ F.map a)`. -/
def liftObj (M : EMBaseChange T S F) (A : T.Algebra) : S.Algebra where
  A := F.obj A.A
  a := M.comparison.app A.A ≫ F.map A.a
  unit := by
    rw [← Category.assoc, M.unit_app]
    calc
      F.map (T.η.app A.A) ≫ F.map A.a =
          F.map (T.η.app A.A ≫ A.a) := (F.map_comp _ _).symm
      _ = F.map (𝟙 A.A) := congrArg F.map A.unit
      _ = 𝟙 (F.obj A.A) := F.map_id A.A
  assoc := by
    have hassoc : F.map (T.μ.app A.A) ≫ F.map A.a =
        F.map (T.map A.a) ≫ F.map A.a := by
      calc
        F.map (T.μ.app A.A) ≫ F.map A.a =
            F.map (T.μ.app A.A ≫ A.a) := (F.map_comp _ _).symm
        _ = F.map (T.map A.a ≫ A.a) := congrArg F.map A.assoc
        _ = F.map (T.map A.a) ≫ F.map A.a := F.map_comp _ _
    have hnat : S.map (F.map A.a) ≫ M.comparison.app A.A =
        M.comparison.app (T.obj A.A) ≫ F.map (T.map A.a) := by
      simpa only [Functor.comp_map] using M.comparison.naturality A.a
    calc
      S.μ.app (F.obj A.A) ≫
          (M.comparison.app A.A ≫ F.map A.a) =
        (S.μ.app (F.obj A.A) ≫ M.comparison.app A.A) ≫
          F.map A.a := (Category.assoc _ _ _).symm
      _ = (S.map (M.comparison.app A.A) ≫
          M.comparison.app (T.obj A.A) ≫ F.map (T.μ.app A.A)) ≫
            F.map A.a :=
        congrArg (fun k => k ≫ F.map A.a) (M.multiplication_app A.A)
      _ = S.map (M.comparison.app A.A) ≫
          M.comparison.app (T.obj A.A) ≫
            (F.map (T.μ.app A.A) ≫ F.map A.a) := by simp only [Category.assoc]
      _ = S.map (M.comparison.app A.A) ≫
          M.comparison.app (T.obj A.A) ≫
            (F.map (T.map A.a) ≫ F.map A.a) :=
        congrArg
          (fun k => S.map (M.comparison.app A.A) ≫
            M.comparison.app (T.obj A.A) ≫ k) hassoc
      _ = S.map (M.comparison.app A.A) ≫
          ((M.comparison.app (T.obj A.A) ≫ F.map (T.map A.a)) ≫
            F.map A.a) := by simp only [Category.assoc]
      _ = S.map (M.comparison.app A.A) ≫
          ((S.map (F.map A.a) ≫ M.comparison.app A.A) ≫
            F.map A.a) :=
        congrArg
          (fun k => S.map (M.comparison.app A.A) ≫ (k ≫ F.map A.a)) hnat.symm
      _ = S.map (M.comparison.app A.A) ≫ S.map (F.map A.a) ≫
          (M.comparison.app A.A ≫ F.map A.a) := by simp only [Category.assoc]
      _ = S.map (M.comparison.app A.A ≫ F.map A.a) ≫
          (M.comparison.app A.A ≫ F.map A.a) := by
        rw [S.map_comp]
        exact (Category.assoc _ _ _).symm

/-- Transport an algebra morphism `f` by the carrier morphism `F.map f.f`. -/
def liftMap (M : EMBaseChange T S F) {A B : T.Algebra} (f : A ⟶ B) :
    M.liftObj A ⟶ M.liftObj B where
  f := F.map f.f
  h := by
    change S.map (F.map f.f) ≫
        (M.comparison.app B.A ≫ F.map B.a) =
      (M.comparison.app A.A ≫ F.map A.a) ≫ F.map f.f
    have hnat : S.map (F.map f.f) ≫ M.comparison.app B.A =
        M.comparison.app A.A ≫ F.map (T.map f.f) := by
      simpa only [Functor.comp_map] using M.comparison.naturality f.f
    have hf : F.map (T.map f.f) ≫ F.map B.a =
        F.map A.a ≫ F.map f.f := by
      simpa only [F.map_comp] using congrArg F.map f.h
    calc
      S.map (F.map f.f) ≫
          (M.comparison.app B.A ≫ F.map B.a) =
        (S.map (F.map f.f) ≫ M.comparison.app B.A) ≫
          F.map B.a := (Category.assoc _ _ _).symm
      _ = (M.comparison.app A.A ≫ F.map (T.map f.f)) ≫
          F.map B.a := congrArg (fun k => k ≫ F.map B.a) hnat
      _ = M.comparison.app A.A ≫
          (F.map (T.map f.f) ≫ F.map B.a) := Category.assoc _ _ _
      _ = M.comparison.app A.A ≫
          (F.map A.a ≫ F.map f.f) :=
        congrArg (fun k => M.comparison.app A.A ≫ k) hf
      _ = (M.comparison.app A.A ≫ F.map A.a) ≫
          F.map f.f := (Category.assoc _ _ _).symm

/-- The algebra transport functor: `(A, a) ↦ (F.obj A, M.comparison.app A ≫ F.map a)`
on objects, and `f ↦ F.map f.f` on carrier morphisms. -/
def lift (M : EMBaseChange T S F) : T.Algebra ⥤ S.Algebra where
  obj := M.liftObj
  map := M.liftMap
  map_id A := by
    apply Algebra.Hom.ext
    change F.map (𝟙 A.A) = 𝟙 (F.obj A.A)
    simp
  map_comp f g := by
    apply Algebra.Hom.ext
    change F.map (f.f ≫ g.f) = F.map f.f ≫ F.map g.f
    simp

/-- Base change of Eilenberg--Moore algebras commutes strictly with forgetting carriers. -/
@[simp]
theorem lift_comp_forget (M : EMBaseChange T S F) :
    M.lift ⋙ S.forget = T.forget ⋙ F :=
  rfl

/-- The identity base-change comparison for a monad. -/
def id (T : Monad C) : EMBaseChange T T (𝟭 C) where
  comparison :=
    { app := fun _ => 𝟙 _
      naturality := by simp }
  unit_app := by simp
  multiplication_app := by simp

/-- The canonical comparison between the lift of identity base change and the identity functor
on the Eilenberg--Moore category. -/
def liftIdIso (T : Monad C) : (id T).lift ≅ 𝟭 T.Algebra :=
  NatIso.ofComponents
    (fun A => Algebra.isoMk (Iso.refl _) (by
      dsimp only [lift, liftObj, id, Functor.id_obj, Iso.refl_hom]
      simp))
    (by
      intro A B f
      apply Algebra.Hom.ext
      change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
      simp)

variable {E : Type u₃} [Category.{v₃} E]
variable {U : Monad E} {G : D ⥤ E}

/-- The composite comparison at `X` is
`N.comparison.app (F.obj X) ≫ G.map (M.comparison.app X)`. -/
def comp (M : EMBaseChange T S F) (N : EMBaseChange S U G) :
    EMBaseChange T U (F ⋙ G) where
  comparison :=
    { app := fun X => N.comparison.app (F.obj X) ≫ G.map (M.comparison.app X)
      naturality := by
        intro X Y f
        simp only [Functor.comp_map, Category.assoc]
        have hn : U.map (G.map (F.map f)) ≫ N.comparison.app (F.obj Y) =
            N.comparison.app (F.obj X) ≫ G.map (S.map (F.map f)) := by
          simpa only [Functor.comp_map] using N.comparison.naturality (F.map f)
        have hm0 : S.map (F.map f) ≫ M.comparison.app Y =
            M.comparison.app X ≫ F.map (T.map f) := by
          simpa only [Functor.comp_map] using M.comparison.naturality f
        have hm : G.map (S.map (F.map f)) ≫ G.map (M.comparison.app Y) =
            G.map (M.comparison.app X) ≫ G.map (F.map (T.map f)) := by
          calc
            G.map (S.map (F.map f)) ≫ G.map (M.comparison.app Y) =
                G.map (S.map (F.map f) ≫ M.comparison.app Y) :=
              (G.map_comp _ _).symm
            _ = G.map (M.comparison.app X ≫ F.map (T.map f)) :=
              congrArg (fun k => G.map k) hm0
            _ = G.map (M.comparison.app X) ≫ G.map (F.map (T.map f)) :=
              G.map_comp _ _
        rw [← Category.assoc]
        have h₁ :
            (U.map (G.map (F.map f)) ≫ N.comparison.app (F.obj Y)) ≫
                G.map (M.comparison.app Y) =
              (N.comparison.app (F.obj X) ≫ G.map (S.map (F.map f))) ≫
                G.map (M.comparison.app Y) :=
          congrArg (fun k => k ≫ G.map (M.comparison.app Y)) hn
        have h₂ :
            (N.comparison.app (F.obj X) ≫ G.map (S.map (F.map f))) ≫
                G.map (M.comparison.app Y) =
              N.comparison.app (F.obj X) ≫
                (G.map (S.map (F.map f)) ≫ G.map (M.comparison.app Y)) :=
          Category.assoc _ _ _
        have h₃ :
            N.comparison.app (F.obj X) ≫
                (G.map (S.map (F.map f)) ≫ G.map (M.comparison.app Y)) =
              N.comparison.app (F.obj X) ≫
                (G.map (M.comparison.app X) ≫ G.map (F.map (T.map f))) :=
          congrArg (fun k => N.comparison.app (F.obj X) ≫ k) hm
        exact h₁.trans (h₂.trans h₃) }
  unit_app := by
    intro X
    change U.η.app (G.obj (F.obj X)) ≫
        N.comparison.app (F.obj X) ≫ G.map (M.comparison.app X) =
      G.map (F.map (T.η.app X))
    have hn := N.unit_app (F.obj X)
    have hm : G.map (S.η.app (F.obj X)) ≫ G.map (M.comparison.app X) =
        G.map (F.map (T.η.app X)) := by
      calc
        G.map (S.η.app (F.obj X)) ≫ G.map (M.comparison.app X) =
            G.map (S.η.app (F.obj X) ≫ M.comparison.app X) :=
          (G.map_comp _ _).symm
        _ = G.map (F.map (T.η.app X)) :=
          congrArg (fun k => G.map k) (M.unit_app X)
    rw [← Category.assoc, hn]
    exact hm
  multiplication_app := by
    intro X
    dsimp only [Functor.comp_obj, Functor.comp_map]
    have hn := N.multiplication_app (F.obj X)
    have hnat :
        U.map (G.map (M.comparison.app X)) ≫ N.comparison.app (F.obj (T.obj X)) =
          N.comparison.app (S.obj (F.obj X)) ≫
            G.map (S.map (M.comparison.app X)) := by
      simpa only [Functor.comp_obj, Functor.comp_map] using
        N.comparison.naturality (M.comparison.app X)
    have hm :
        G.map (S.μ.app (F.obj X)) ≫ G.map (M.comparison.app X) =
          G.map (S.map (M.comparison.app X) ≫
            M.comparison.app (T.obj X) ≫ F.map (T.μ.app X)) := by
      calc
        G.map (S.μ.app (F.obj X)) ≫ G.map (M.comparison.app X) =
            G.map (S.μ.app (F.obj X) ≫ M.comparison.app X) :=
          (G.map_comp _ _).symm
        _ = G.map (S.map (M.comparison.app X) ≫
            M.comparison.app (T.obj X) ≫ F.map (T.μ.app X)) :=
          congrArg (fun k => G.map k) (M.multiplication_app X)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn hnat hm
    rw [reassoc_of% hn]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [hm]
    simp only [G.map_comp]
    slice_lhs 2 3 => rw [← hnat]
    slice_lhs 1 2 => rw [← U.map_comp]
    simp only [Category.assoc]

/-- The canonical composition comparison between the lift of composite base change
and the composite of its two algebra transport functors. -/
def liftCompIso (M : EMBaseChange T S F) (N : EMBaseChange S U G) :
    (M.comp N).lift ≅ M.lift ⋙ N.lift :=
  NatIso.ofComponents
    (fun A => Algebra.isoMk (Iso.refl _) (by
      dsimp only [lift, liftObj, comp, Functor.comp_obj, Iso.refl_hom]
      simp only [U.map_id, Category.id_comp, G.map_comp, Functor.comp_map, Category.comp_id,
        Category.assoc]))
    (by
      intro A B f
      apply Algebra.Hom.ext
      dsimp only [lift, liftMap, comp, Functor.comp_obj, Functor.comp_map,
        Iso.refl_hom, Category.comp_id, Category.id_comp]
      change G.map (F.map f.f) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (F.map f.f)
      simp)

variable {F₁ F₂ F₃ : C ⥤ D}

/-- A carrier natural transformation `α : F₁ ⟶ F₂` whose components satisfy the square

$$S(\alpha_X) \gg \lambda^N_X = \lambda^M_X \gg \alpha_{TX}$$

for every `X : C`, where `λ^M` and `λ^N` are the comparisons of `M` and `N`. -/
structure TwoCell (M : EMBaseChange T S F₁) (N : EMBaseChange T S F₂) where
  /-- The transformation between the underlying carrier functors. -/
  carrier : F₁ ⟶ F₂
  /-- Compatibility with the lax monad comparisons. -/
  compatibility_app : ∀ X,
    S.map (carrier.app X) ≫ N.comparison.app X =
      M.comparison.app X ≫ carrier.app (T.obj X)

namespace TwoCell

variable {M : EMBaseChange T S F₁} {N : EMBaseChange T S F₂}
variable {P : EMBaseChange T S F₃}

/-- The identity 2-cell on an Eilenberg--Moore base change. -/
def id (M : EMBaseChange T S F₁) : TwoCell M M where
  carrier := 𝟙 F₁
  compatibility_app := by simp

/-- Vertical composition of 2-cells. -/
def comp (α : TwoCell M N) (β : TwoCell N P) : TwoCell M P where
  carrier := α.carrier ≫ β.carrier
  compatibility_app := by
    intro X
    dsimp only [NatTrans.comp_app]
    rw [S.map_comp, Category.assoc, β.compatibility_app]
    have h := congrArg (fun k => k ≫ β.carrier.app (T.obj X))
      (α.compatibility_app X)
    exact (Category.assoc _ _ _).symm.trans
      (h.trans (Category.assoc _ _ _))

variable {G₁ G₂ : D ⥤ E}
variable {M₁ : EMBaseChange T S F₁} {M₂ : EMBaseChange T S F₂}
variable {N₁ : EMBaseChange S U G₁} {N₂ : EMBaseChange S U G₂}

/-- Binary horizontal composition of compatible carrier transformations. Its carrier component
at `X` is `β.carrier.app (F₁.obj X) ≫ G₂.map (α.carrier.app X)`. -/
def hcomp (α : TwoCell M₁ M₂) (β : TwoCell N₁ N₂) :
    TwoCell (M₁.comp N₁) (M₂.comp N₂) where
  carrier := α.carrier ◫ β.carrier
  compatibility_app := by
    intro X
    rw [NatTrans.hcomp_app, NatTrans.hcomp_app]
    change
      U.map (β.carrier.app (F₁.obj X) ≫ G₂.map (α.carrier.app X)) ≫
            (N₂.comparison.app (F₂.obj X) ≫
              G₂.map (M₂.comparison.app X)) =
        (N₁.comparison.app (F₁.obj X) ≫
            G₁.map (M₁.comparison.app X)) ≫
          (β.carrier.app (F₁.obj (T.obj X)) ≫
            G₂.map (α.carrier.app (T.obj X)))
    rw [U.map_comp]
    simp only [Category.assoc]
    slice_lhs 2 3 => exact N₂.comparison.naturality (α.carrier.app X)
    slice_lhs 1 2 => exact β.compatibility_app (F₁.obj X)
    simp only [Functor.comp_map]
    slice_lhs 3 4 => exact (G₂.map_comp _ _).symm
    slice_lhs 3 4 => rw [α.compatibility_app X]
    have hmap : G₂.map
        (M₁.comparison.app X ≫ α.carrier.app (T.obj X)) =
      G₂.map (M₁.comparison.app X) ≫
        G₂.map (α.carrier.app (T.obj X)) :=
      G₂.map_comp _ _
    rw [hmap]
    slice_lhs 2 3 => exact
      (β.carrier.naturality (M₁.comparison.app X)).symm
    simp only [Functor.comp_obj, Category.assoc]

/-- A compatible 2-cell of carrier base changes lifts to a natural transformation of
Eilenberg--Moore algebra transport functors. -/
def lift (α : TwoCell M N) : M.lift ⟶ N.lift where
  app A :=
    { f := α.carrier.app A.A
      h := by
        change S.map (α.carrier.app A.A) ≫
            (N.comparison.app A.A ≫ F₂.map A.a) =
          (M.comparison.app A.A ≫ F₁.map A.a) ≫ α.carrier.app A.A
        rw [← Category.assoc, α.compatibility_app]
        calc
          (M.comparison.app A.A ≫ α.carrier.app (T.obj A.A)) ≫
              F₂.map A.a =
            M.comparison.app A.A ≫
              (α.carrier.app (T.obj A.A) ≫ F₂.map A.a) :=
            Category.assoc _ _ _
          _ = M.comparison.app A.A ≫
              (F₁.map A.a ≫ α.carrier.app A.A) :=
            congrArg (fun k => M.comparison.app A.A ≫ k)
              (α.carrier.naturality A.a).symm
          _ = (M.comparison.app A.A ≫ F₁.map A.a) ≫
              α.carrier.app A.A := (Category.assoc _ _ _).symm }
  naturality := by
    intro A B f
    apply Algebra.Hom.ext
    exact α.carrier.naturality f.f

/-- Lifting preserves identity 2-cells. -/
@[simp]
theorem lift_id (M : EMBaseChange T S F₁) : (id M).lift = 𝟙 M.lift := by
  ext A
  rfl

/-- Lifting preserves vertical composition of 2-cells. -/
@[simp]
theorem lift_comp (α : TwoCell M N) (β : TwoCell N P) :
    (α.comp β).lift = α.lift ≫ β.lift := by
  ext A
  rfl

/-- Eilenberg--Moore lifting respects binary horizontal composition through the canonical
composition comparisons between algebra transport functors. -/
theorem lift_hcomp (α : TwoCell M₁ M₂) (β : TwoCell N₁ N₂) :
    (α.hcomp β).lift =
      (M₁.liftCompIso N₁).hom ≫ (α.lift ◫ β.lift) ≫
        (M₂.liftCompIso N₂).inv := by
  ext A
  simp [lift, hcomp, EMBaseChange.liftCompIso, EMBaseChange.lift,
    EMBaseChange.liftObj, EMBaseChange.liftMap, NatIso.ofComponents, Algebra.isoMk]

/-- A carrier isomorphism `e : F₁ ≅ F₂` whose forward map satisfies the monad-comparison
square lifts to an isomorphism of algebra transport functors. At the algebra `(A, a)`, the
forward and inverse carrier components are `e.hom.app A` and `e.inv.app A`, respectively. -/
def liftIso (e : F₁ ≅ F₂)
    (compatibility_app : ∀ X,
      S.map (e.hom.app X) ≫ N.comparison.app X =
        M.comparison.app X ≫ e.hom.app (T.obj X)) :
    M.lift ≅ N.lift :=
  NatIso.ofComponents
    (fun A => Algebra.isoMk (e.app A.A) (by
      change S.map (e.hom.app A.A) ≫
          (N.comparison.app A.A ≫ F₂.map A.a) =
        (M.comparison.app A.A ≫ F₁.map A.a) ≫ e.hom.app A.A
      rw [← Category.assoc, compatibility_app]
      calc
        (M.comparison.app A.A ≫ e.hom.app (T.obj A.A)) ≫ F₂.map A.a =
          M.comparison.app A.A ≫
            (e.hom.app (T.obj A.A) ≫ F₂.map A.a) := Category.assoc _ _ _
        _ = M.comparison.app A.A ≫
            (F₁.map A.a ≫ e.hom.app A.A) :=
          congrArg (fun k => M.comparison.app A.A ≫ k)
            (e.hom.naturality A.a).symm
        _ = (M.comparison.app A.A ≫ F₁.map A.a) ≫ e.hom.app A.A :=
          (Category.assoc _ _ _).symm))
    (by
      intro A B f
      apply Algebra.Hom.ext
      exact e.hom.naturality f.f)

end TwoCell

section LiftAdjunction

variable {G₁ : D ⥤ C}

/-- An adjunction of carrier functors lifts to their Eilenberg--Moore categories when its unit
and counit are 2-cells for the corresponding monad base changes.

The two compatibility hypotheses are equations on the carrier unit and counit. The
lifted triangle identities follow from the triangle identities of the carrier adjunction. -/
def liftAdjunction (M : EMBaseChange T S F₁) (N : EMBaseChange S T G₁)
    (adj : F₁ ⊣ G₁)
    (unitCompatibility : ∀ X,
      T.map (adj.unit.app X) ≫ (M.comp N).comparison.app X =
        (id T).comparison.app X ≫ adj.unit.app (T.obj X))
    (counitCompatibility : ∀ X,
      S.map (adj.counit.app X) ≫ (id S).comparison.app X =
        (N.comp M).comparison.app X ≫ adj.counit.app (S.obj X)) :
    M.lift ⊣ N.lift := by
  let ηCell : TwoCell (id T) (M.comp N) :=
    { carrier := adj.unit
      compatibility_app := unitCompatibility }
  let εCell : TwoCell (N.comp M) (id S) :=
    { carrier := adj.counit
      compatibility_app := counitCompatibility }
  exact
    { unit := (EMBaseChange.liftIdIso T).inv ≫ ηCell.lift ≫
        (EMBaseChange.liftCompIso M N).hom
      counit := (EMBaseChange.liftCompIso N M).inv ≫ εCell.lift ≫
        (EMBaseChange.liftIdIso S).hom
      left_triangle_components := by
        intro A
        apply Algebra.Hom.ext
        change F₁.map (𝟙 A.A ≫ adj.unit.app A.A ≫ 𝟙 (G₁.obj (F₁.obj A.A))) ≫
            (𝟙 (F₁.obj (G₁.obj (F₁.obj A.A))) ≫
              adj.counit.app (F₁.obj A.A) ≫ 𝟙 (F₁.obj A.A)) = 𝟙 (F₁.obj A.A)
        have hη : 𝟙 A.A ≫ adj.unit.app A.A ≫ 𝟙 (G₁.obj (F₁.obj A.A)) =
            adj.unit.app A.A :=
          (Category.id_comp _).trans (Category.comp_id _)
        have hε : 𝟙 (F₁.obj (G₁.obj (F₁.obj A.A))) ≫
            adj.counit.app (F₁.obj A.A) ≫ 𝟙 (F₁.obj A.A) =
              adj.counit.app (F₁.obj A.A) :=
          (Category.id_comp _).trans (Category.comp_id _)
        exact (congrArg (fun q => F₁.map q ≫
            (𝟙 (F₁.obj (G₁.obj (F₁.obj A.A))) ≫
              adj.counit.app (F₁.obj A.A) ≫ 𝟙 (F₁.obj A.A))) hη).trans
          ((congrArg (fun q => F₁.map (adj.unit.app A.A) ≫ q) hε).trans
            (adj.left_triangle_components A.A))
      right_triangle_components := by
        intro A
        apply Algebra.Hom.ext
        change (𝟙 (G₁.obj A.A) ≫ adj.unit.app (G₁.obj A.A) ≫
            𝟙 (G₁.obj (F₁.obj (G₁.obj A.A)))) ≫
              G₁.map (𝟙 (F₁.obj (G₁.obj A.A)) ≫ adj.counit.app A.A ≫ 𝟙 A.A) =
            𝟙 (G₁.obj A.A)
        have hη : 𝟙 (G₁.obj A.A) ≫ adj.unit.app (G₁.obj A.A) ≫
            𝟙 (G₁.obj (F₁.obj (G₁.obj A.A))) = adj.unit.app (G₁.obj A.A) :=
          (Category.id_comp _).trans (Category.comp_id _)
        have hε : 𝟙 (F₁.obj (G₁.obj A.A)) ≫ adj.counit.app A.A ≫ 𝟙 A.A =
            adj.counit.app A.A :=
          (Category.id_comp _).trans (Category.comp_id _)
        exact (congrArg (fun q => q ≫
            G₁.map (𝟙 (F₁.obj (G₁.obj A.A)) ≫ adj.counit.app A.A ≫ 𝟙 A.A)) hη).trans
          ((congrArg (fun q => adj.unit.app (G₁.obj A.A) ≫ G₁.map q) hε).trans
            (adj.right_triangle_components A.A)) }

end LiftAdjunction

end EMBaseChange

/-- For monads `T` on `C` and `S` on `D` and `F : C ⥤ D`, an invertible natural comparison
`λ : F ⋙ S ≅ T ⋙ F` between functors `C ⥤ D`. Its forward map satisfies for every `X : C`:

$$\eta^S_{FX} \gg \lambda_X = F(\eta^T_X),$$

$$\mu^S_{FX} \gg \lambda_X = S(\lambda_X) \gg \lambda_{TX} \gg F(\mu^T_X).$$

The structure extends `EMBaseChange` with invertibility of that same comparison. -/
structure StrongEMBaseChange extends EMBaseChange T S F where
  /-- Invertibility of the inherited comparison `F ⋙ S ⟶ T ⋙ F`. -/
  comparison_isIso : IsIso comparison

attribute [instance] StrongEMBaseChange.comparison_isIso

namespace StrongEMBaseChange

variable {T S F}

/-- The natural isomorphism determined by the inherited invertible comparison. -/
def comparisonIso (M : StrongEMBaseChange T S F) :
    F ⋙ S.toFunctor ≅ T.toFunctor ⋙ F :=
  asIso M.comparison

/-- The forward map of the derived isomorphism is the inherited comparison itself. -/
@[simp]
theorem comparisonIso_hom (M : StrongEMBaseChange T S F) :
    M.comparisonIso.hom = M.comparison :=
  rfl

/-- The inverse of the derived isomorphism is the categorical inverse of the base comparison. -/
@[simp]
theorem comparisonIso_inv (M : StrongEMBaseChange T S F) :
    M.comparisonIso.inv = inv M.comparison :=
  rfl

/-- The functor induced by a strong base-change comparison on Eilenberg--Moore algebras. -/
def lift (M : StrongEMBaseChange T S F) : T.Algebra ⥤ S.Algebra :=
  M.toEMBaseChange.lift

/-- The natural comparison of free-algebra transports. Its carrier component at `X` is
`M.comparison.app X : S.obj (F.obj X) ⟶ F.obj (T.obj X)`. -/
def freeIso (M : StrongEMBaseChange T S F) :
    F ⋙ S.free ≅ T.free ⋙ M.lift :=
  NatIso.ofComponents
    (fun X => Algebra.isoMk (M.comparisonIso.app X) (by
      change S.map (M.comparison.app X) ≫
          (M.comparison.app (T.obj X) ≫ F.map (T.μ.app X)) =
        S.μ.app (F.obj X) ≫ M.comparison.app X
      simpa only [Category.assoc] using (M.multiplication_app X).symm))
    (by
      intro X Y f
      apply Algebra.Hom.ext
      change S.map (F.map f) ≫ M.comparison.app Y =
        M.comparison.app X ≫ F.map (T.map f)
      simpa only [Functor.comp_map] using M.comparison.naturality f)

/-- The strong lift commutes strictly with the two forgetful functors. -/
@[simp]
theorem lift_comp_forget (M : StrongEMBaseChange T S F) :
    M.lift ⋙ S.forget = T.forget ⋙ F :=
  rfl

/-- The identity monad comparison, with invertibility of its identity components. -/
def id (T : Monad C) : StrongEMBaseChange T T (𝟭 C) where
  toEMBaseChange := EMBaseChange.id T
  comparison_isIso := by
    let _ : ∀ X : C, IsIso ((EMBaseChange.id T).comparison.app X) := fun X => by
      change IsIso (𝟙 (T.obj X))
      infer_instance
    exact NatIso.isIso_of_isIso_app _

/-- The lift of the identity strong comparison is the identity Eilenberg--Moore functor. -/
def liftIdIso (T : Monad C) : (id T).lift ≅ 𝟭 T.Algebra :=
  EMBaseChange.liftIdIso T

variable {E : Type u₃} [Category.{v₃} E]
variable {U : Monad E} {G : D ⥤ E}

/-- Strong Eilenberg--Moore base-change comparisons compose. -/
def comp (M : StrongEMBaseChange T S F) (N : StrongEMBaseChange S U G) :
    StrongEMBaseChange T U (F ⋙ G) where
  toEMBaseChange := M.toEMBaseChange.comp N.toEMBaseChange
  comparison_isIso := by
    let _ : ∀ X : C,
        IsIso ((M.toEMBaseChange.comp N.toEMBaseChange).comparison.app X) := fun X => by
      change IsIso (N.comparison.app (F.obj X) ≫ G.map (M.comparison.app X))
      infer_instance
    exact NatIso.isIso_of_isIso_app _

/-- The compositor on Eilenberg--Moore lifts underlying composite strong base change. -/
def liftCompIso (M : StrongEMBaseChange T S F) (N : StrongEMBaseChange S U G) :
    (M.comp N).lift ≅ M.lift ⋙ N.lift :=
  EMBaseChange.liftCompIso M.toEMBaseChange N.toEMBaseChange

end StrongEMBaseChange

end Monad

end CategoryTheory

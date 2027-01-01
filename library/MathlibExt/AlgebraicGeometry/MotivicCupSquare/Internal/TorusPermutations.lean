/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicCycleProducts
import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.ExternalProducts
import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.TorusTransposition
import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Powers
import MathlibExt.AlgebraicGeometry.MotivicFinitePowerCycles
import MathlibExt.AlgebraicTopology.SimplicialObject.IntervalHomotopy
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-!
# Permutations of the coordinates of the reduced torus

Let `F` be the presheaf with transfers of the reduced torus with `q` coordinates over a field. The
permutations of the coordinates act on the singular simplicial Nisnevich sheaf of `F`, and on its
alternating face map complex each of them is chain homotopic to the multiplication by its sign.

The results on cup squares use two consequences: every section of `F` is the class of a finite
correspondence, and exchanging the two factors of the products of cycles with values in the reduced
torus with `q + q` coordinates is given by a map which is homotopic to a sign.
-/

set_option autoImplicit false

/-! ## Maps of tori and their action on the reduced torus presheaves

A map `ρ` from the coordinates of a torus to those of another one induces a morphism of tori, whose
ring map sends a monomial with exponents `v` to the one with exponents `v ∘ ρ`. Permutations of
the coordinates act on the presheaf with transfers of the reduced torus, the quotient of the
presheaf with transfers represented by the torus by the images of the insertions of a unit
coordinate. The class in this quotient of a finite correspondence followed by the morphism of a map
`ρ` which is not surjective is zero.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicReducedTorusMaps

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels MotivicCycleProducts
open MotivicCupSquare.Internal
open WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted

/-! ### Coordinate maps of tori -/

section Tori

variable {k : Type} [Field k] {P : SmoothProductSystem k} (A : StandardSchemes P)

/- Two maps of algebras from a ring of Laurent polynomials over a field are equal when they agree
on the monomials with coefficient `1`. -/
private theorem torusRing_algHom_ext {a : ℕ} {B : Type*} [Semiring B] [Algebra k B]
    {f g : torusRing k a →ₐ[k] B}
    (h : ∀ v : Fin a → ℤ, f (AddMonoidAlgebra.single v 1) = g (AddMonoidAlgebra.single v 1)) :
    f = g := by
  apply AddMonoidAlgebra.algHom_ext
  · exact h
  · ext

/- The morphism of tori given by a map `ρ` of the coordinates, followed by the one given by a map
`ρ'`, is the one given by `ρ' ∘ ρ`. -/
private theorem coordinateMap_comp {a b c : ℕ} (ρ : Fin a → Fin b) (ρ' : Fin b → Fin c) :
    coordinateMap A ρ ≫ coordinateMap A ρ' = coordinateMap A (ρ' ∘ ρ) := by
  rw [coordinateMap, coordinateMap, torusMap_comp, coordinateMap]
  congr 1
  apply torusRing_algHom_ext
  intro v
  simp only [AlgHom.comp_apply, coordinateRingMap_single]
  rfl

private theorem coordinateMap_id (a : ℕ) : coordinateMap A (id : Fin a → Fin a) = 𝟙 _ := by
  have h : coordinateRingMap (k := k) (id : Fin a → Fin a) = AlgHom.id k _ := by
    apply torusRing_algHom_ext
    intro v
    rw [coordinateRingMap_single]
    rfl
  rw [coordinateMap, h]
  apply Over.OverMorphism.ext
  change (A.torusIso a).hom ≫ Spec.map (𝟙 _) ≫ (A.torusIso a).inv = 𝟙 _
  simp

private theorem unitInsertion_eq_coordinateMap (n : ℕ) (l : Fin (n + 1)) :
    A.unitInsertion n l = coordinateMap A l.succAbove := by
  rw [insertion, coordinateMap]
  congr 1
  apply torusRing_algHom_ext
  intro v
  rw [A.torusMaps.monomial_eq, coordinateRingMap_single]
  rfl

/- A coordinate map which misses a coordinate factors through the insertion of a unit there. -/
private theorem coordinateMap_eq_comp_unitInsertion {a n : ℕ} (ρ : Fin a → Fin (n + 1))
    (l : Fin (n + 1))
    (h : ∀ m, ρ m ≠ l) : ∃ ρ' : Fin a → Fin n,
      coordinateMap A ρ = coordinateMap A ρ' ≫ A.unitInsertion n l := by
  choose ρ' hρ' using fun m => Fin.exists_succAbove_eq (h m)
  refine ⟨ρ', ?_⟩
  rw [unitInsertion_eq_coordinateMap, coordinateMap_comp]
  congr 1
  funext m
  exact (hρ' m).symm

end Tori

/-! ### Elements of represented presheaves and classes in the reduced torus -/

section Classes

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  (R : RepresentableSystem D G)

/- The section over `U` of the presheaf with transfers represented by `X` given by a finite
correspondence from `U` to `X`. -/
private def element {X U : CorrespondenceObject D G} (a : U ⟶ X) :
    ((R.functor.obj X).obj).obj (op U) :=
  ((eqToHom (R.object_eq X)).hom.app (op U)) (((R.model X).valueIso U).inv (ULift.up a))

/- Let `a` be a finite correspondence from `U` to `X`. The restriction, along a finite
correspondence `c` from `V` to `U`, of the section given by `a` of the presheaf with transfers
represented by `X` is the section given by `c` followed by `a`. -/
private theorem element_restrict {X U V : CorrespondenceObject D G} (c : V ⟶ U) (a : U ⟶ X) :
    (R.functor.obj X).obj.map c.op (element R a) = element R (c ≫ a) := by
  have h₁ := (eqToHom (R.object_eq X)).hom.naturality_apply c.op
    (((R.model X).valueIso U).inv (ULift.up a))
  have h₂ : (R.model X).object.obj.map c.op (((R.model X).valueIso U).inv (ULift.up a)) =
      ((R.model X).valueIso V).inv (ULift.up (c ≫ a)) :=
    (((R.model X).valueIso V).hom_inv_id_apply _).symm.trans
      (congrArg (fun y => ((R.model X).valueIso V).inv y) ((R.model X).action_eq U V c a))
  exact h₁.symm.trans (congrArg _ h₂)

private theorem element_map {X Y U : CorrespondenceObject D G} (f : X ⟶ Y) (a : U ⟶ X) :
    (R.functor.map f).hom.app (op U) (element R a) = element R (a ≫ f) := by
  let e := (R.model Y).valueIso U
  have h := (e.hom_inv_id_apply _).symm.trans
    (congrArg (fun y => e.inv y) (R.target_eq X Y U f a))
  have h' := congrArg (fun y => (eqToHom (R.object_eq Y)).hom.app (op U) y) h
  refine Eq.trans ?_ h'
  have hc : eqToHom (R.object_eq X) ≫ R.functor.map f =
      (eqToHom (R.object_eq X) ≫ R.functor.map f ≫ eqToHom (R.object_eq Y).symm) ≫
        eqToHom (R.object_eq Y) := by simp
  exact congrArg (fun g : (R.model X).object ⟶ R.functor.obj Y => g.hom.app (op U)
    (((R.model X).valueIso U).inv (ULift.up a))) hc

/- Every section over `U` of the presheaf with transfers represented by `X` is given by a finite
correspondence from `U` to `X`. -/
private theorem element_surjective {X U : CorrespondenceObject D G}
    (x : ((R.functor.obj X).obj).obj (op U)) :
    ∃ a : U ⟶ X, element R a = x := by
  let y := ((eqToHom (R.object_eq X).symm).hom.app (op U)) x
  refine ⟨(((R.model X).valueIso U).hom y).down, ?_⟩
  have h₁ : ((R.model X).valueIso U).inv (ULift.up (((R.model X).valueIso U).hom y).down) = y :=
    ((R.model X).valueIso U).hom_inv_id_apply y
  have h₂ : eqToHom (R.object_eq X).symm ≫ eqToHom (R.object_eq X) = 𝟙 _ := by simp
  refine (congrArg _ h₁).trans ?_
  exact congrArg (fun g : R.functor.obj X ⟶ R.functor.obj X => g.hom.app (op U) x) h₂

/- The section of the presheaf with transfers represented by `X` given by the sum of two finite
correspondences to `X` is the sum of the sections which they give. -/
private theorem element_add {X U : CorrespondenceObject D G} (a b : U ⟶ X) :
    element R (a + b) = element R a + element R b := by
  have h : a + b = (show Cycles U.scheme X.scheme from a) +
      (show Cycles U.scheme X.scheme from b) :=
    Finsupp.ext fun z => CorrespondenceAdditivity.add_coeff U X a b z
  rw [h]
  unfold element
  rw [← map_add, ← map_add]
  rfl

variable {R} (T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R))

/- The projection from the presheaf with transfers represented by a torus to that of the reduced
torus. -/
private def reducedProjection (q : ℕ) : (R.functor.obj ⟨A.torus q⟩).obj ⟶ (T.reduced q).object.obj
    :=
  torusProjection (D := D) (G := G) (P := P) (A := A) (R := R) q ≫ (T.reduced q).iso.inv

/- The class of a finite correspondence to a torus in the presheaf with transfers of the reduced
torus. -/
private def reducedClass {q : ℕ} {U : CorrespondenceObject D G} (z : U ⟶ ⟨A.torus q⟩) :
    ((T.reduced q).object.obj).obj (op U) :=
  (reducedProjection T q).app (op U) (element R z)

/- The projection from the presheaf with transfers represented by a torus to that of the reduced
torus is an epimorphism. -/
private instance reducedProjection_epi (q : ℕ) : Epi (reducedProjection T q) := by
  have : Epi (torusProjection (D := D) (G := G) (P := P) (A := A) (R := R) q) := by
    cases q with
    | zero => exact inferInstanceAs (Epi (𝟙 _))
    | succ q => exact inferInstanceAs (Epi (cokernel.π _))
  unfold reducedProjection
  infer_instance

/- Let `z` be a finite correspondence from `U` to a torus. The restriction, along a finite
correspondence `c` from `V` to `U`, of the class of `z` in the reduced torus is the class of `c`
followed by `z`. -/
private theorem reducedClass_restrict {q : ℕ} {U V : CorrespondenceObject D G} (c : V ⟶ U)
    (z : U ⟶ ⟨A.torus q⟩) :
    (T.reduced q).object.obj.map c.op (reducedClass T z) = reducedClass T (c ≫ z) :=
  ((reducedProjection T q).naturality_apply c.op (element R z)).symm.trans
    (congrArg _ (element_restrict R c z))

/- Every section over `U` of the presheaf with transfers of the reduced torus is the class of a
finite correspondence from `U` to the torus. -/
private theorem reducedClass_surjective {q : ℕ} {U : CorrespondenceObject D G}
    (x : ((T.reduced q).object.obj).obj (op U)) :
    ∃ z : U ⟶ ⟨A.torus q⟩, reducedClass T z = x := by
  have h : Epi ((reducedProjection T q).app (op U)) := inferInstance
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 h x
  obtain ⟨z, rfl⟩ := element_surjective R y
  exact ⟨z, hy⟩

/- The class in the reduced torus of the sum of two finite correspondences to the torus is the sum
of their classes. -/
private theorem reducedClass_add {q : ℕ} {U : CorrespondenceObject D G} (z w : U ⟶ ⟨A.torus q⟩) :
    reducedClass T (z + w) = reducedClass T z + reducedClass T w := by
  unfold reducedClass
  rw [element_add, map_add]

private theorem unitInsertion_reducedProjection (n : ℕ) (l : Fin (n + 1)) :
    (R.functor.map (show (⟨A.torus n⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus (n + 1)⟩ from
      graphCycle G (A.unitInsertion n l))).hom ≫ reducedProjection T (n + 1) = 0 := by
  have h : (R.functor.map (show (⟨A.torus n⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus (n + 1)⟩ from
      graphCycle G (A.unitInsertion n l))).hom ≫
        torusProjection (D := D) (G := G) (P := P) (A := A) (R := R) (n + 1) = 0 := by
    change _ ≫ cokernel.π _ = 0
    rw [← Sigma.ι_comp_desc (fun i : Fin (n + 1) =>
      (R.functor.map (show (⟨A.torus n⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus (n + 1)⟩ from
        graphCycle G (A.unitInsertion n i))).hom) l, Category.assoc, cokernel.condition,
      Limits.comp_zero]
  rw [reducedProjection, ← Category.assoc, h, Limits.zero_comp]

/- The class of a correspondence which factors through the insertion of a unit is zero. -/
private theorem reducedClass_unitInsertion {n : ℕ} (l : Fin (n + 1)) {U : CorrespondenceObject D G}
    (z : U ⟶ ⟨A.torus n⟩) :
    reducedClass T (z ≫ (graphFunctor D G).map (A.unitInsertion n l)) = 0 := by
  unfold reducedClass
  rw [← element_map]
  exact congrArg (fun g : (R.functor.obj ⟨A.torus n⟩).obj ⟶ _ => g.app (op U) (element R z))
    (unitInsertion_reducedProjection T n l)

/- Let `ρ` be a map from the coordinates of a torus to those of a second one, which is not
surjective. For every finite correspondence `z` to the first torus, the class in the reduced second
torus of `z` followed by the morphism of tori given by `ρ` is zero. -/
private theorem reducedClass_coordinateMap_eq_zero {a n : ℕ} (ρ : Fin a → Fin (n + 1))
    (h : ¬ Function.Surjective ρ) {U : CorrespondenceObject D G} (z : U ⟶ ⟨A.torus a⟩) :
    reducedClass T (z ≫ (graphFunctor D G).map (coordinateMap A ρ)) = 0 := by
  obtain ⟨l, hl⟩ := not_forall.1 h
  obtain ⟨ρ', hρ'⟩ := coordinateMap_eq_comp_unitInsertion A ρ l (not_exists.1 hl)
  rw [hρ', Functor.map_comp, ← Category.assoc]
  exact reducedClass_unitInsertion T l _

/- Morphisms from the reduced torus are determined by their values on classes. -/
private theorem reduced_hom_ext {q : ℕ} {F : (CorrespondenceObject D G)ᵒᵖ ⥤ ModuleCat.{1} ℤ}
    {f g : (T.reduced q).object.obj ⟶ F}
    (h : ∀ (U : CorrespondenceObject D G) (z : U ⟶ ⟨A.torus q⟩),
      f.app (op U) (reducedClass T z) = g.app (op U) (reducedClass T z)) : f = g := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := reducedClass_surjective T (U := U.unop) x
  exact h U.unop z

/- Let `π` be a permutation of the coordinates of a torus over a field. There is an endomorphism of
the presheaf with transfers of the reduced torus which sends the class of every finite
correspondence `z` to the torus to the class of `z` followed by the morphism of tori given by `π`.
-/
private theorem exists_reducedPerm (q : ℕ) (π : Equiv.Perm (Fin q)) :
    ∃ φ : (T.reduced q).object ⟶ (T.reduced q).object,
      ∀ (U : CorrespondenceObject D G) (z : U ⟶ ⟨A.torus q⟩),
        φ.hom.app (op U) (reducedClass T z) =
          reducedClass T (z ≫ (graphFunctor D G).map (coordinateMap A π)) := by
  cases q with
  | zero =>
    refine ⟨𝟙 _, fun U z => ?_⟩
    have h : coordinateMap A π = 𝟙 _ := by
      rw [← coordinateMap_id]
      congr 1
      exact Subsingleton.elim _ _
    rw [h, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    rfl
  | succ n =>
    let L := R.functor.map ((graphFunctor D G).map (coordinateMap A π))
    have hL : Sigma.desc (fun i : Fin (n + 1) =>
        (R.functor.map (show (⟨A.torus n⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus (n + 1)⟩ from
          graphCycle G (A.unitInsertion n i))).hom) ≫ L.hom ≫ reducedProjection T (n + 1) = 0 := by
      apply Sigma.hom_ext
      intro l
      rw [Sigma.ι_comp_desc_assoc, Limits.comp_zero, ← Category.assoc]
      have h₁ : (R.functor.map ((graphFunctor D G).map (A.unitInsertion n l))).hom ≫ L.hom =
          (R.functor.map ((graphFunctor D G).map
            (A.unitInsertion n l ≫ coordinateMap A π))).hom := by
        rw [Functor.map_comp, Functor.map_comp]
        rfl
      obtain ⟨ρ', hρ'⟩ := coordinateMap_eq_comp_unitInsertion A (π ∘ l.succAbove) (π l)
        (fun m h => Fin.succAbove_ne l m (π.injective h))
      have h₂ : A.unitInsertion n l ≫ coordinateMap A π =
          coordinateMap A ρ' ≫ A.unitInsertion n (π l) := by
        rw [← hρ', unitInsertion_eq_coordinateMap, coordinateMap_comp]
      have h₃ : (R.functor.map ((graphFunctor D G).map
          (coordinateMap A ρ' ≫ A.unitInsertion n (π l)))).hom =
          (R.functor.map ((graphFunctor D G).map (coordinateMap A ρ'))).hom ≫
            (R.functor.map ((graphFunctor D G).map (A.unitInsertion n (π l)))).hom := by
        rw [Functor.map_comp, Functor.map_comp]
        rfl
      refine (congrArg (· ≫ reducedProjection T (n + 1)) h₁).trans ?_
      rw [h₂, h₃, Category.assoc]
      refine (congrArg (_ ≫ ·) (unitInsertion_reducedProjection T n (π l))).trans ?_
      rw [Limits.comp_zero]
    refine ⟨ObjectProperty.homMk ((T.reduced (n + 1)).iso.hom ≫ cokernel.desc _ _ hL),
      fun U z => ?_⟩
    have h₁ : reducedProjection T (n + 1) ≫ (T.reduced (n + 1)).iso.hom ≫ cokernel.desc _ _ hL =
        L.hom ≫ reducedProjection T (n + 1) := by
      change (torusProjection (D := D) (G := G) (P := P) (A := A) (R := R) (n + 1) ≫
        (T.reduced (n + 1)).iso.inv) ≫ _ = _
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      exact cokernel.π_desc _ _ _
    refine (congrArg (fun g : (R.functor.obj ⟨A.torus (n + 1)⟩).obj ⟶ _ =>
      g.app (op U) (element R z)) h₁).trans ?_
    exact congrArg (fun y => (reducedProjection T (n + 1)).app (op U) y)
      (element_map R ((graphFunctor D G).map (coordinateMap A π)) z)

/- The action of a permutation of the coordinates on the presheaf with transfers of the reduced
torus. -/
private def reducedPerm {q : ℕ} (π : Equiv.Perm (Fin q)) :
    (T.reduced q).object ⟶ (T.reduced q).object := (exists_reducedPerm T q π).choose

/- The action on the reduced torus of a permutation `π` of the coordinates sends the class of a
finite correspondence `z` to the torus to the class of `z` followed by the morphism of tori given by
`π`. -/
private theorem reducedPerm_class {q : ℕ} (π : Equiv.Perm (Fin q)) {U : CorrespondenceObject D G}
    (z : U ⟶ ⟨A.torus q⟩) :
    (reducedPerm T π).hom.app (op U) (reducedClass T z) =
      reducedClass T (z ≫ (graphFunctor D G).map (coordinateMap A π)) :=
  (exists_reducedPerm T q π).choose_spec U z

/- The identity permutation of the coordinates acts as the identity on the presheaf with transfers
of the reduced torus. -/
private theorem reducedPerm_one (q : ℕ) : reducedPerm T (1 : Equiv.Perm (Fin q)) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply reduced_hom_ext
  intro U z
  have h : coordinateMap A (1 : Equiv.Perm (Fin q)) = 𝟙 _ := coordinateMap_id A q
  rw [reducedPerm_class, h, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  rfl

/- The action on the presheaf with transfers of the reduced torus of a product `π * π'` of
permutations of the coordinates is the action of `π'` followed by that of `π`. -/
private theorem reducedPerm_mul {q : ℕ} (π π' : Equiv.Perm (Fin q)) :
    reducedPerm T (π * π') = reducedPerm T π' ≫ reducedPerm T π := by
  apply ObjectProperty.hom_ext
  apply reduced_hom_ext
  intro U z
  have h₁ : (reducedPerm T π' ≫ reducedPerm T π).hom.app (op U) (reducedClass T z) =
      (reducedPerm T π).hom.app (op U) ((reducedPerm T π').hom.app (op U) (reducedClass T z)) := rfl
  have h₂ : coordinateMap A ⇑(π * π') = coordinateMap A π' ≫ coordinateMap A π :=
    (coordinateMap_comp A π' π).symm
  rw [h₁, reducedPerm_class, reducedPerm_class, reducedPerm_class, h₂, Functor.map_comp,
    Category.assoc]

/- The projection from the presheaf with transfers represented by a torus with `n + 1` coordinates
to that of the reduced torus has a section. -/
private theorem exists_reducedSection (n : ℕ) :
    ∃ σ : (T.reduced (n + 1)).object.obj ⟶ (R.functor.obj ⟨A.torus (n + 1)⟩).obj,
      σ ≫ reducedProjection T (n + 1) = 𝟙 _ := by
  let L : SmoothScheme k ⥤ TransferPresheaves D G :=
    graphFunctor D G ⋙ R.functor ⋙ (IsAdditiveTransferPresheaf D G).ι
  obtain ⟨s, hs⟩ := reduced_summand (fun i => L.map (A.unitInsertion n i))
    (fun i => L.map (projection A n i))
    (fun i => by rw [← Functor.map_comp, insertion_projection, L.map_id])
    (fun i j => by simp only [← Functor.map_comp, projection_comm A n i j])
  refine ⟨(T.reduced (n + 1)).iso.hom ≫ s, ?_⟩
  have hs' : s ≫ torusProjection (D := D) (G := G) (P := P) (A := A) (R := R) (n + 1) = 𝟙 _ := hs
  rw [reducedProjection, Category.assoc, reassoc_of% hs', Iso.hom_inv_id]

end Classes

end MathlibExt.AlgebraicGeometry.MotivicReducedTorusMaps

end

/-! ## Suslin complexes and the action of transpositions on the reduced torus

For a presheaf `𝓖` on smooth schemes over a field, the presheaves `U ↦ 𝓖(Δᵐ × U)`, where `Δᵐ` is
the algebraic simplex, form a simplicial presheaf. A natural family of maps
`𝓖(V) ⟶ 𝓖'(Δ¹ × V)` gives a simplicial homotopy between the maps at the two ends of the
interval. For the reduced torus, this section constructs a simplicial homotopy between zero and
the sum of the identity and of the action of a transposition of the coordinates.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicSuslinHomotopy

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels MotivicCycleProducts
open MotivicReducedTorusMaps MotivicFinitePowerCycles MotivicCupSquare.Internal
open MotivicAffinePowerQuotient (pairExt)
open scoped Simplicial

section Products

variable {k : Type} [Field k] {P : SmoothProductSystem k} {X Y : SmoothScheme k}

private theorem productMap_id_right (f : X ⟶ Y) (W : SmoothScheme k) :
    productMap P f (𝟙 W) = (P.tensor.map f).app W := by
  rw [productMap, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

private theorem tensor_map_fst (W : SmoothScheme k) (f : X ⟶ Y) :
    (P.tensor.obj W).map f ≫ (P.geometry W Y).fst = (P.geometry W X).fst := by
  have h := P.map_fst W W X Y (𝟙 W) f
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact (Category.id_comp _).symm.trans h

private theorem tensor_map_snd (W : SmoothScheme k) (f : X ⟶ Y) :
    (P.tensor.obj W).map f ≫ (P.geometry W Y).snd = (P.geometry W X).snd ≫ f := by
  have h := P.map_snd W W X Y (𝟙 W) f
  rw [CategoryTheory.Functor.map_id] at h
  exact (Category.id_comp _).symm.trans h

private theorem tensor_map_app_fst (f : X ⟶ Y) (W : SmoothScheme k) :
    (P.tensor.map f).app W ≫ (P.geometry Y W).fst = (P.geometry X W).fst ≫ f := by
  have h := P.map_fst X Y W W f (𝟙 W)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

/- Morphisms to `Y × X` whose second coordinate is the identity of `X` are natural in `X`. -/
private theorem comp_productLift_id {X' : SmoothScheme k} (f : X' ⟶ X) (a : X ⟶ Y) (a' : X' ⟶ Y)
    (h : f ≫ a = a') : f ≫ productLift P a (𝟙 X) =
      productLift P a' (𝟙 X') ≫ (P.tensor.obj Y).map f := by
  apply pairExt P
  · refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (productLift_fst P _ _)).trans ?_)
    refine h.trans (Eq.symm ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (productLift P a' (𝟙 X') ≫ ·) (tensor_map_fst Y f)).trans
      (productLift_fst P _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (productLift_snd P _ _)).trans ?_)
    refine (Category.comp_id f).trans (Eq.symm ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (productLift P a' (𝟙 X') ≫ ·) (tensor_map_snd Y f)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ f) (productLift_snd P _ _)).trans (Category.id_comp f)

end Products

section Suslin

variable {k : Type} [Field k] {P : SmoothProductSystem k} (A : StandardSchemes P)
  {𝒞 : Type*} [Category* 𝒞]

/- For a presheaf `𝓖` on smooth schemes over a field, the simplicial presheaf `U ↦ 𝓖(Δᵐ × U)`,
where `Δᵐ` is the algebraic simplex. -/
private def suslin (𝓖 : (SmoothScheme k)ᵒᵖ ⥤ 𝒞) : SimplicialObject ((SmoothScheme k)ᵒᵖ ⥤ 𝒞) where
  obj m := (P.tensor.obj (A.simplex.obj m.unop)).op ⋙ 𝓖
  map a := Functor.whiskerRight (NatTrans.op (P.tensor.map (A.simplex.map a.unop))) 𝓖
  map_id m := by ext U; simp
  map_comp a b := by ext U; simp

/- The map of simplicial presheaves from `U ↦ 𝓖(Δᵐ × U)` to `U ↦ 𝓖'(Δᵐ × U)` given by a map of
presheaves `𝓖 ⟶ 𝓖'`. -/
private def suslinMap {𝓖 𝓖' : (SmoothScheme k)ᵒᵖ ⥤ 𝒞} (φ : 𝓖 ⟶ 𝓖') : suslin A 𝓖 ⟶ suslin A 𝓖' where
  app m := Functor.whiskerLeft (P.tensor.obj (A.simplex.obj m.unop)).op φ
  naturality m m' a := by ext U; exact φ.naturality _

/- The morphism `Δᵐ × U ⟶ Δ¹ × (Δᵐ × U)` whose first coordinate is given by a map `[m] ⟶ [1]` and
whose second coordinate is the identity. -/
private def intervalPoint {m : SimplexCategory} (θ : m ⟶ ⦋1⦌) (U : SmoothScheme k) :
    P.obj (A.simplex.obj m) U ⟶ P.obj (A.simplex.obj ⦋1⦌) (P.obj (A.simplex.obj m) U) :=
  productLift P ((P.geometry _ _).fst ≫ A.simplex.map θ) (𝟙 _)

variable {A} {𝓖 𝓖' : (SmoothScheme k)ᵒᵖ ⥤ 𝒞}

/- The family of maps over the interval from the simplicial presheaf `U ↦ 𝓖(Δᵐ × U)` to
`U ↦ 𝓖'(Δᵐ × U)` given by a natural family of maps `𝓖(V) ⟶ 𝓖'(Δ¹ × V)`. -/
private def suslinFamily (Ψ : 𝓖 ⟶ (P.tensor.obj (A.simplex.obj ⦋1⦌)).op ⋙ 𝓖') {m : SimplexCategory}
    (θ : m ⟶ ⦋1⦌) : (suslin A 𝓖).obj (op m) ⟶ (suslin A 𝓖').obj (op m) where
  app U := Ψ.app (op (P.obj (A.simplex.obj m) U.unop)) ≫ 𝓖'.map (intervalPoint A θ U.unop).op
  naturality U V f := by
    have h : (P.tensor.obj (A.simplex.obj m)).map f.unop ≫ intervalPoint A θ U.unop =
        intervalPoint A θ V.unop ≫ (P.tensor.obj (A.simplex.obj ⦋1⦌)).map
          ((P.tensor.obj (A.simplex.obj m)).map f.unop) := by
      refine comp_productLift_id _ _ _ ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (tensor_map_fst _ _))
    have hn := Ψ.naturality ((P.tensor.obj (A.simplex.obj m)).map f.unop).op
    change 𝓖.map _ ≫ Ψ.app _ ≫ _ = (Ψ.app _ ≫ _) ≫ 𝓖'.map _
    rw [Category.assoc, ← 𝓖'.map_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans ?_)
    rw [Category.assoc]
    congr 1
    refine (𝓖'.map_comp _ _).symm.trans ?_
    congr 1
    exact congrArg Quiver.Hom.op h.symm

private theorem suslinFamily_naturality (Ψ : 𝓖 ⟶ (P.tensor.obj (A.simplex.obj ⦋1⦌)).op ⋙ 𝓖')
    {m m' : SimplexCategory} (a : m' ⟶ m) (θ : m ⟶ ⦋1⦌) :
    (suslin A 𝓖).map a.op ≫ suslinFamily Ψ (a ≫ θ) =
      suslinFamily Ψ θ ≫ (suslin A 𝓖').map a.op := by
  apply NatTrans.ext
  funext U
  have h : (P.tensor.map (A.simplex.map a)).app U.unop ≫ intervalPoint A θ U.unop =
      intervalPoint A (a ≫ θ) U.unop ≫ (P.tensor.obj (A.simplex.obj ⦋1⦌)).map
        ((P.tensor.map (A.simplex.map a)).app U.unop) := by
    refine comp_productLift_id _ _ _ ?_
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensor_map_app_fst _ _)).trans
      (Category.assoc _ _ _))
  have hn := Ψ.naturality ((P.tensor.map (A.simplex.map a)).app U.unop).op
  change 𝓖.map _ ≫ Ψ.app _ ≫ _ = (Ψ.app _ ≫ _) ≫ 𝓖'.map _
  rw [Category.assoc, ← 𝓖'.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans ?_)
  rw [Category.assoc]
  congr 1
  refine (𝓖'.map_comp _ _).symm.trans ?_
  congr 1
  exact congrArg Quiver.Hom.op h.symm

/- A natural family of maps `𝓖(V) ⟶ 𝓖'(Δ¹ × V)` has the value `Φ : 𝓖 ⟶ 𝓖'` at the vertex `ε` of the
interval when its composition with the restriction to this vertex is `Φ`. -/
private def IsValueAt (Ψ : 𝓖 ⟶ (P.tensor.obj (A.simplex.obj ⦋1⦌)).op ⋙ 𝓖') (ε : Fin 2)
    (Φ : 𝓖 ⟶ 𝓖') : Prop :=
  ∀ (V : SmoothScheme k) (θ : V ⟶ A.simplex.obj ⦋0⦌),
    Ψ.app (op V) ≫ 𝓖'.map (productLift P (θ ≫ A.simplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε))
      (𝟙 V)).op = Φ.app (op V)

/- Let a natural family of maps `𝓖(V) ⟶ 𝓖'(Δ¹ × V)` have the value `Φ : 𝓖 ⟶ 𝓖'` at the vertex `ε`
of the interval. At the constant maps `[m] ⟶ [1]` with value `ε`, the family over the interval which
it gives, from `U ↦ 𝓖(Δᵐ × U)` to `U ↦ 𝓖'(Δᵐ × U)`, is the map induced by `Φ`. -/
private theorem suslinFamily_const {Ψ : 𝓖 ⟶ (P.tensor.obj (A.simplex.obj ⦋1⦌)).op ⋙ 𝓖'}
    {ε : Fin 2} {Φ : 𝓖 ⟶ 𝓖'} (h : IsValueAt Ψ ε Φ) (m : SimplexCategoryᵒᵖ) :
    suslinFamily Ψ (SimplexCategory.const m.unop ⦋1⦌ ε) = (suslinMap A Φ).app m := by
  apply NatTrans.ext
  funext U
  have h₁ : SimplexCategory.const m.unop ⦋1⦌ ε =
      SimplexCategory.const m.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ ε := by
    ext x : 3
    rfl
  have h₂ : intervalPoint A (SimplexCategory.const m.unop ⦋1⦌ ε) U.unop =
      productLift P (((P.geometry _ _).fst ≫ A.simplex.map (SimplexCategory.const m.unop ⦋0⦌ 0)) ≫
        A.simplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε)) (𝟙 _) := by
    rw [intervalPoint, h₁, Functor.map_comp, Category.assoc]
    rfl
  change Ψ.app _ ≫ 𝓖'.map (intervalPoint A (SimplexCategory.const m.unop ⦋1⦌ ε) U.unop).op = Φ.app _
  rw [h₂]
  exact h _ _

/- Let `Φ₀` and `Φ₁` be the values at the vertices `0` and `1` of the interval of a natural family
of maps `𝓖(V) ⟶ 𝓖'(Δ¹ × V)`. The maps of simplicial presheaves from `U ↦ 𝓖(Δᵐ × U)` to
`U ↦ 𝓖'(Δᵐ × U)` induced by `Φ₀` and `Φ₁` are simplicially homotopic. -/
private theorem nonempty_suslinHomotopy (Ψ : 𝓖 ⟶ (P.tensor.obj (A.simplex.obj ⦋1⦌)).op ⋙ 𝓖')
    {Φ₀ Φ₁ : 𝓖 ⟶ 𝓖'} (h₀ : IsValueAt Ψ 0 Φ₀) (h₁ : IsValueAt Ψ 1 Φ₁) :
    Nonempty (SimplicialObject.Homotopy (suslinMap A Φ₀) (suslinMap A Φ₁)) :=
  ⟨SimplicialObject.IntervalHomotopy.toHomotopy
    { map := fun _ θ => suslinFamily Ψ θ
      naturality := suslinFamily_naturality Ψ
      map_zero := fun m => suslinFamily_const h₀ (op m)
      map_one := fun m => suslinFamily_const h₁ (op m) }⟩

end Suslin

section Reduced

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  (R : RepresentableSystem D G)

/- The isomorphism of groups between the finite correspondences from `U` to `X` and the sections
over `U` of the presheaf with transfers represented by `X`. -/
private def elementEquiv (X U : CorrespondenceObject D G) :
    (U ⟶ X) ≃+ ((R.functor.obj X).obj).obj (op U) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun a => element R a) (element_add R))
    ⟨fun a b h => by
      let e := ((eqToIso (R.object_eq X)))
      have h₁ : ((R.model X).valueIso U).inv (ULift.up a) =
          ((R.model X).valueIso U).inv (ULift.up b) := by
        have h₂ := congrArg (fun y => (e.inv.hom.app (op U)) y) h
        have h₃ (y : (R.model X).object.obj.obj (op U)) :
            (e.inv.hom.app (op U)) ((e.hom.hom.app (op U)) y) = y :=
          congrArg (fun g : (R.model X).object ⟶ (R.model X).object => g.hom.app (op U) y)
            e.hom_inv_id
        exact (h₃ _).symm.trans (h₂.trans (h₃ _))
      have h₂ := congrArg (fun y => ((R.model X).valueIso U).hom y) h₁
      have h₃ (y : liftedCycleModule U.scheme X.scheme) :
          ((R.model X).valueIso U).hom (((R.model X).valueIso U).inv y) = y :=
        ((R.model X).valueIso U).inv_hom_id_apply y
      exact ULift.up_injective ((h₃ _).symm.trans (h₂.trans (h₃ _))), element_surjective R⟩

/- An additive map between modules over the integers, as a morphism of modules. -/
private def integerHom {M N : ModuleCat.{1} ℤ} (f : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := map_add f
      map_smul' := fun z t => (congrArg f (int_smul_eq_zsmul _ z t)).trans
        ((map_zsmul f z t).trans (int_smul_eq_zsmul _ z _).symm) }

/- The restriction to smooth schemes of the presheaf with transfers represented by a smooth scheme
`X`. Its sections over `U` are given by the finite correspondences from `U` to `X`. -/
private abbrev representedPresheaf (X : SmoothScheme k) : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ :=
  graphRestriction D G (R.functor.obj ⟨X⟩).obj

private theorem correspondence_add_eq {U X : CorrespondenceObject D G} (a b : U ⟶ X) :
    a + b = (show Cycles U.scheme X.scheme from a) + (show Cycles U.scheme X.scheme from b) :=
  Finsupp.ext fun z => CorrespondenceAdditivity.add_coeff U X a b z

/- The map of represented presheaves given by a family of additive maps from the finite
correspondences from `V` to `X` to those from `W × V` to `Y`, natural in `V`. -/
private def crossedMap {W X Y : SmoothScheme k}
    (Φ : ∀ V : SmoothScheme k, Cycles V X →+ Cycles (P.obj W V) Y)
    (hΦ : ∀ {V V' : SmoothScheme k} (f : V' ⟶ V) (z : Cycles V X),
      Φ V' (composeCycles D (graphCycle G f) z) =
        composeCycles D (graphCycle G ((P.tensor.obj W).map f)) (Φ V z)) :
    representedPresheaf R X ⟶ (P.tensor.obj W).op ⋙ representedPresheaf R Y where
  app V := integerHom
    (((elementEquiv R ⟨Y⟩ ⟨P.obj W V.unop⟩).toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun z : (⟨V.unop⟩ : CorrespondenceObject D G) ⟶ ⟨X⟩ =>
        (show (⟨P.obj W V.unop⟩ : CorrespondenceObject D G) ⟶ ⟨Y⟩ from Φ V.unop z))
        (fun z z' => (congrArg (Φ V.unop) (correspondence_add_eq z z')).trans
          ((map_add (Φ V.unop) _ _).trans (correspondence_add_eq _ _).symm)))).comp
      (elementEquiv R ⟨X⟩ ⟨V.unop⟩).symm.toAddMonoidHom)
  naturality V V' f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (elementEquiv R ⟨X⟩ ⟨V.unop⟩).surjective x
    have h₁ : (representedPresheaf R X).map f (element R z) =
        element R ((graphFunctor D G).map f.unop ≫ z) := element_restrict R _ z
    have h₂ (V : SmoothScheme k) (z : (⟨V⟩ : CorrespondenceObject D G) ⟶ ⟨X⟩) :
        (elementEquiv R ⟨X⟩ ⟨V⟩).symm (element R z) = z :=
      (elementEquiv R ⟨X⟩ ⟨V⟩).symm_apply_apply z
    change element R (show (⟨P.obj W V'.unop⟩ : CorrespondenceObject D G) ⟶ ⟨Y⟩ from
      Φ V'.unop ((elementEquiv R ⟨X⟩ ⟨V'.unop⟩).symm
        ((representedPresheaf R X).map f (element R z)))) =
      (representedPresheaf R Y).map ((P.tensor.obj W).map f.unop).op
        (element R (show (⟨P.obj W V.unop⟩ : CorrespondenceObject D G) ⟶ ⟨Y⟩ from
          Φ V.unop ((elementEquiv R ⟨X⟩ ⟨V.unop⟩).symm (element R z))))
    rw [h₁, h₂, h₂]
    refine Eq.trans ?_ (element_restrict R _ _).symm
    exact congrArg (fun a : Cycles (P.obj W V'.unop) Y => element R
      (show (⟨P.obj W V'.unop⟩ : CorrespondenceObject D G) ⟶ ⟨Y⟩ from a)) (hΦ f.unop z)

private theorem crossedMap_element {W X Y V : SmoothScheme k}
    (Φ : ∀ V : SmoothScheme k, Cycles V X →+ Cycles (P.obj W V) Y)
    (hΦ : ∀ {V V' : SmoothScheme k} (f : V' ⟶ V) (z : Cycles V X),
      Φ V' (composeCycles D (graphCycle G f) z) =
        composeCycles D (graphCycle G ((P.tensor.obj W).map f)) (Φ V z))
    (z : (⟨V⟩ : CorrespondenceObject D G) ⟶ ⟨X⟩) :
    (crossedMap R Φ hΦ).app (op V) (element R z) =
      element R (show (⟨P.obj W V⟩ : CorrespondenceObject D G) ⟶ ⟨Y⟩ from Φ V z) := by
  have h₂ : (elementEquiv R ⟨X⟩ ⟨V⟩).symm (element R z) = z :=
    (elementEquiv R ⟨X⟩ ⟨V⟩).symm_apply_apply z
  change element R (show (⟨P.obj W V⟩ : CorrespondenceObject D G) ⟶ ⟨Y⟩ from
    Φ V ((elementEquiv R ⟨X⟩ ⟨V⟩).symm (element R z))) = _
  rw [h₂]

end Reduced

section ReducedTorus

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} (T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R))

/- The restriction to smooth schemes of the presheaf with transfers of the reduced torus with `q`
coordinates. -/
private abbrev reducedPresheaf (q : ℕ) : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ :=
  graphRestriction D G (T.reduced q).object.obj

/- The restriction to smooth schemes of the projection from the presheaf with transfers represented
by a torus to that of the reduced torus. -/
private def reducedMap (q : ℕ) : representedPresheaf R (A.torus q) ⟶ reducedPresheaf T q :=
  Functor.whiskerLeft (graphFunctor D G).op (reducedProjection T q)

/- A section of the restriction to smooth schemes of the projection from the presheaf with
transfers represented by a torus with `n + 1` coordinates to that of the reduced torus. -/
private def reducedSection (n : ℕ) :
    reducedPresheaf T (n + 1) ⟶ representedPresheaf R (A.torus (n + 1)) :=
  Functor.whiskerLeft (graphFunctor D G).op (exists_reducedSection T n).choose

private theorem reducedSection_spec (n : ℕ) : reducedSection T n ≫ reducedMap T (n + 1) = 𝟙 _ := by
  have h := (exists_reducedSection T n).choose_spec
  exact congrArg (Functor.whiskerLeft (graphFunctor D G).op) h

/- The action of a permutation of the coordinates on the presheaf on smooth schemes of the reduced
torus. -/
private def permMap {q : ℕ} (π : Equiv.Perm (Fin q)) : reducedPresheaf T q ⟶ reducedPresheaf T q :=
  Functor.whiskerLeft (graphFunctor D G).op (reducedPerm T π).hom

/- The action of a permutation `π` of the coordinates on the presheaf on smooth schemes of the
reduced torus sends the class of a finite correspondence `z` from `V` to the torus to the class of
`z` followed by the morphism of tori given by `π`. -/
private theorem permMap_class {q : ℕ} (π : Equiv.Perm (Fin q)) {V : SmoothScheme k}
    (z : (⟨V⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus q⟩) :
    (permMap T π).app (op V) (reducedClass T z) =
      reducedClass T (z ≫ (graphFunctor D G).map (coordinateMap A π)) := reducedPerm_class T π z

/- The identity permutation of the coordinates acts as the identity on the presheaf on smooth
schemes of the reduced torus. -/
private theorem permMap_one (q : ℕ) : permMap T (1 : Equiv.Perm (Fin q)) = 𝟙 _ := by
  rw [permMap, reducedPerm_one]
  rfl

/- The action on the presheaf on smooth schemes of the reduced torus of a product `π * π'` of
permutations of the coordinates is the action of `π'` followed by that of `π`. -/
private theorem permMap_mul {q : ℕ} (π π' : Equiv.Perm (Fin q)) :
    permMap T (π * π') = permMap T π' ≫ permMap T π := by
  rw [permMap, reducedPerm_mul]
  rfl

/- The structure morphism of the zeroth algebraic simplex is an isomorphism. -/
private instance simplex_zero_isIso_hom : IsIso (A.simplex.obj ⦋0⦌).scheme.hom := by
  have : IsIso P.unit.scheme.hom := by rw [P.unit_base]; infer_instance
  have : IsIso A.simplexUnit.hom.left :=
    inferInstanceAs (IsIso (schemeFunctor.map A.simplexUnit.hom))
  rw [← Over.w A.simplexUnit.hom]
  infer_instance

/- The morphism from a smooth scheme to the zeroth algebraic simplex, which is a point. -/
private def toVertex (A : StandardSchemes P) (X : SmoothScheme k) : X ⟶ A.simplex.obj ⦋0⦌ :=
  Over.homMk (X.scheme.hom ≫ inv (A.simplex.obj ⦋0⦌).scheme.hom) (by simp)

/- **Transpositions act as `-1` on the reduced torus up to homotopy.** Let `F` be the presheaf on
smooth schemes of the reduced torus, over a field. On the simplicial presheaf `U ↦ F(Δᵐ × U)`, the
sum of the identity and of the action of the transposition of two distinct coordinates is
simplicially homotopic to zero. -/
private theorem nonempty_transpositionHomotopy {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    Nonempty (SimplicialObject.Homotopy
      (suslinMap A (𝟙 _ + permMap T (Equiv.swap (j.succAbove i) j)))
      (suslinMap A (0 : reducedPresheaf T (n + 1) ⟶ reducedPresheaf T (n + 1)))) := by
  obtain ⟨c, ρ₁, ρ₂, hρ₁, hρ₂, hc⟩ := exists_transposition_deformation D G A j i
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_crossing C c
  let Ψ : reducedPresheaf T (n + 1) ⟶
      (P.tensor.obj (A.simplex.obj ⦋1⦌)).op ⋙ reducedPresheaf T (n + 1) :=
    reducedSection T n ≫ crossedMap R Φ hΦ ≫
      Functor.whiskerLeft (P.tensor.obj (A.simplex.obj ⦋1⦌)).op (reducedMap T (n + 1))
  -- the inclusion of an end of the interval, and the value of `Ψ` there
  let p (ε : Fin 2) : A.torus (n + 1) ⟶ P.obj (A.simplex.obj ⦋1⦌) (A.torus (n + 1)) :=
    productLift P (toVertex A _ ≫ A.simplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε)) (𝟙 _)
  have hΨ (ε : Fin 2) {V : SmoothScheme k} (θ : V ⟶ A.simplex.obj ⦋0⦌)
      (x : (reducedPresheaf T (n + 1)).obj (op V)) :
      ∃ z : (⟨V⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus (n + 1)⟩, reducedClass T z = x ∧
        (reducedPresheaf T (n + 1)).map
          (productLift P (θ ≫ A.simplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε)) (𝟙 V)).op
            (Ψ.app (op V) x) =
          reducedClass T (z ≫ (show (⟨A.torus (n + 1)⟩ : CorrespondenceObject D G) ⟶
            ⟨A.torus (n + 1)⟩ from composeCycles D (graphCycle G (p ε)) c)) := by
    obtain ⟨z, hz⟩ := element_surjective R ((reducedSection T n).app (op V) x)
    refine ⟨z, ?_, ?_⟩
    · have h := congrArg (fun g : reducedPresheaf T (n + 1) ⟶ _ => g.app (op V) x)
        (reducedSection_spec T n)
      change (reducedMap T (n + 1)).app (op V) ((reducedSection T n).app (op V) x) = x at h
      rw [← hz] at h
      exact h
    · have h₁ : Ψ.app (op V) x = reducedClass T (show (⟨P.obj (A.simplex.obj ⦋1⦌) V⟩ :
          CorrespondenceObject D G) ⟶ ⟨A.torus (n + 1)⟩ from Φ V z) := by
        change (reducedMap T (n + 1)).app _ ((crossedMap R Φ hΦ).app (op V)
          ((reducedSection T n).app (op V) x)) = _
        rw [← hz, crossedMap_element]
        rfl
      rw [h₁]
      refine (reducedClass_restrict T _ _).trans ?_
      congr 1
      exact hΦ' (A.simplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε)) θ (toVertex A _) _ (p ε)
        (productLift_fst P _ _) (productLift_snd P _ _) (productLift_fst P _ _)
        (productLift_snd P _ _) z
  have hp (ε : Fin 2) := hc (p ε) (toVertex A _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε)
    (productLift_fst P _ _) (productLift_snd P _ _)
  refine nonempty_suslinHomotopy Ψ (fun V θ => ?_) (fun V θ => ?_)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl, hz⟩ := hΨ 0 θ x
    refine hz.trans ?_
    have h : (show (⟨A.torus (n + 1)⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus (n + 1)⟩ from
        composeCycles D (graphCycle G (p 0)) c) = 𝟙 _ +
          (graphFunctor D G).map (coordinateMap A (Equiv.swap (j.succAbove i) j)) :=
      ((hp 0).1 rfl).trans ((congrArg (· + graphCycle G _)
        ((graphFunctor D G).map_id (A.torus (n + 1)))).trans (correspondence_add_eq _ _).symm)
    have hid : z ≫ 𝟙 ((graphFunctor D G).obj (A.torus (n + 1))) = z := Category.comp_id z
    rw [h, Preadditive.comp_add, hid, reducedClass_add, ← permMap_class]
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl, hz⟩ := hΨ 1 θ x
    refine hz.trans ?_
    have h : (show (⟨A.torus (n + 1)⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus (n + 1)⟩ from
        composeCycles D (graphCycle G (p 1)) c) = (graphFunctor D G).map (coordinateMap A ρ₁) +
          (graphFunctor D G).map (coordinateMap A ρ₂) :=
      ((hp 1).2 rfl).trans (correspondence_add_eq _ _).symm
    rw [h, Preadditive.comp_add, reducedClass_add, reducedClass_coordinateMap_eq_zero T _ hρ₁,
      reducedClass_coordinateMap_eq_zero T _ hρ₂, add_zero]
    rfl

end ReducedTorus

end MathlibExt.AlgebraicGeometry.MotivicSuslinHomotopy

end

/-! ## Permutations of the coordinates act on Tate complexes by their signs

The simplicial Nisnevich sheaf of the reduced torus with `q` coordinates carries an action of the
permutations of the coordinates. On its alternating face map complex, a permutation is chain
homotopic to the multiplication by its sign.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicSingularPermutations

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels MotivicCycleProducts
open MotivicReducedTorusMaps MotivicSuslinHomotopy MotivicCupSquare.Internal
open scoped Simplicial

/- The Nisnevich sheafification of presheaves of abelian groups on smooth schemes over a field. -/
private abbrev nisSheafify {k : Type} [Field k]
    [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] :
    ((SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ) ⥤ NisModules (k := k) :=
  presheafToSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)

/- The canonical map from a presheaf of abelian groups to its Nisnevich sheafification. -/
private abbrev nisUnit {k : Type} [Field k]
    [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
    (𝓖 : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ) : 𝓖 ⟶ (nisSheafify.obj 𝓖).obj :=
  (sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).unit.app 𝓖

section Signs

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} (T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R))
  {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟]
  (Φ : ((SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ) ⥤ 𝒟)

/- For an additive functor `Φ`, the chain map between the alternating complexes of
`Φ(U ↦ 𝓖(Δᵐ × U))` and `Φ(U ↦ 𝓖'(Δᵐ × U))` given by a map of presheaves `𝓖 ⟶ 𝓖'`. -/
private abbrev suslinChainMap {𝓖 𝓖' : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ} (φ : 𝓖 ⟶ 𝓖') :
    (AlgebraicTopology.alternatingFaceMapComplex 𝒟).obj
        (((SimplicialObject.whiskering _ _).obj Φ).obj (suslin A 𝓖)) ⟶
      (AlgebraicTopology.alternatingFaceMapComplex 𝒟).obj
        (((SimplicialObject.whiskering _ _).obj Φ).obj (suslin A 𝓖')) :=
  (AlgebraicTopology.alternatingFaceMapComplex 𝒟).map
    (((SimplicialObject.whiskering _ _).obj Φ).map (suslinMap A φ))

variable {𝓖 𝓖' 𝓖'' : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ}

private theorem suslinChainMap_f (φ : 𝓖 ⟶ 𝓖') (n : ℕ) :
    (suslinChainMap (A := A) Φ φ).f n =
      Φ.map (Functor.whiskerLeft (P.tensor.obj (A.simplex.obj ⦋n⦌)).op φ) := rfl

private theorem suslinChainMap_id : suslinChainMap (A := A) Φ (𝟙 𝓖) = 𝟙 _ := by
  ext n
  exact Φ.map_id _

private theorem suslinChainMap_comp (φ : 𝓖 ⟶ 𝓖') (ψ : 𝓖' ⟶ 𝓖'') :
    suslinChainMap (A := A) Φ (φ ≫ ψ) = suslinChainMap Φ φ ≫ suslinChainMap Φ ψ := by
  ext n
  rw [HomologicalComplex.comp_f, suslinChainMap_f, suslinChainMap_f, suslinChainMap_f,
    ← Φ.map_comp]
  rfl

variable [Φ.Additive]

private theorem suslinChainMap_add (φ ψ : 𝓖 ⟶ 𝓖') :
    suslinChainMap (A := A) Φ (φ + ψ) = suslinChainMap Φ φ + suslinChainMap Φ ψ := by
  ext n
  rw [HomologicalComplex.add_f_apply, suslinChainMap_f, suslinChainMap_f, suslinChainMap_f,
    ← Φ.map_add]
  rfl

private theorem suslinChainMap_zero : suslinChainMap (A := A) Φ (0 : 𝓖 ⟶ 𝓖') = 0 := by
  ext n
  exact Φ.map_zero _ _

/- **Permutations of the coordinates act by their signs up to homotopy.** On the alternating
complex of the presheaves `U ↦ F(Δᵐ × U)`, for the reduced torus `F` and after any additive
functor, a permutation of the coordinates is chain homotopic to the multiplication by its
sign. -/
private theorem nonempty_homotopy_perm {q : ℕ} (π : Equiv.Perm (Fin q)) :
    Nonempty (Homotopy (suslinChainMap (A := A) Φ (permMap T π))
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) • 𝟙 _)) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    refine ⟨Homotopy.ofEq ?_⟩
    rw [permMap_one, suslinChainMap_id, Equiv.Perm.sign_one, Units.val_one, one_smul]
  | swap_mul f x y hxy ih =>
    obtain ⟨hf⟩ := ih
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := x.pos; omega⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxy
    obtain ⟨h⟩ := nonempty_transpositionHomotopy T y i
    have h₀ := (h.whiskerRight Φ).toChainHomotopy
    have h₁ : Homotopy (𝟙 _ + suslinChainMap (A := A) Φ
        (permMap T (Equiv.swap (y.succAbove i) y))) 0 := by
      rw [← suslinChainMap_id, ← suslinChainMap_add, ← suslinChainMap_zero (A := A)]
      exact h₀
    have h₂ : Homotopy (suslinChainMap (A := A) Φ (permMap T (Equiv.swap (y.succAbove i) y)))
        (-𝟙 _) := (Homotopy.ofEq (by abel)).trans
          ((h₁.add (Homotopy.refl (-𝟙 _))).trans (Homotopy.ofEq (zero_add _)))
    refine ⟨(Homotopy.ofEq ?_).trans ((hf.comp h₂).trans (Homotopy.ofEq ?_))⟩
    · rw [permMap_mul, suslinChainMap_comp]
    · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Preadditive.comp_neg, Category.comp_id]
      simp

end Signs

section SingularComplex

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}

/- The tensor functor `W ⊗ -` on finite correspondences sends the graph of a morphism `f` to the
graph of `W × f`. -/
private theorem tensor_map_graph (C : CorrespondenceProductModel D G P E) (W : SmoothScheme k)
    {U V : SmoothScheme k} (f : U ⟶ V) :
    (C.tensor.obj ⟨W⟩).map ((graphFunctor D G).map f) ≫ eqToHom (C.objects_eq ⟨W⟩ ⟨V⟩) =
      eqToHom (C.objects_eq ⟨W⟩ ⟨U⟩) ≫ (graphFunctor D G).map ((P.tensor.obj W).map f) := by
  have h := C.maps_eq ⟨W⟩ ⟨W⟩ ⟨U⟩ ⟨V⟩ (𝟙 _) ((graphFunctor D G).map f)
  have hid : (C.tensor.map (𝟙 (⟨W⟩ : CorrespondenceObject D G))).app ⟨U⟩ = 𝟙 _ :=
    congrArg (fun b => b.app ⟨U⟩) (C.tensor.map_id ⟨W⟩)
  rw [hid, Category.id_comp] at h
  have h' : externalHomOf E ((graphFunctor D G).map (𝟙 W)) ((graphFunctor D G).map f) =
      (graphFunctor D G).map ((P.tensor.obj W).map f) := by
    rw [externalHomOf_graph C, productMap_id_left]
  rw [← h', ← cancel_epi (eqToHom (C.objects_eq ⟨W⟩ ⟨U⟩).symm), eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, CategoryTheory.Functor.map_id]
  exact h

/- The tensor functor on finite correspondences sends, in its first variable, the graph of a
morphism `g` to the graph of `g × U`. -/
private theorem tensor_map_app_graph (C : CorrespondenceProductModel D G P E)
    {W W' : SmoothScheme k}
    (g : W ⟶ W') (U : SmoothScheme k) :
    (C.tensor.map ((graphFunctor D G).map g)).app ⟨U⟩ ≫ eqToHom (C.objects_eq ⟨W'⟩ ⟨U⟩) =
      eqToHom (C.objects_eq ⟨W⟩ ⟨U⟩) ≫ (graphFunctor D G).map ((P.tensor.map g).app U) := by
  have h := C.maps_eq ⟨W⟩ ⟨W'⟩ ⟨U⟩ ⟨U⟩ ((graphFunctor D G).map g) (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  have h' : externalHomOf E ((graphFunctor D G).map g) ((graphFunctor D G).map (𝟙 U)) =
      (graphFunctor D G).map ((P.tensor.map g).app U) := by
    rw [externalHomOf_graph C, productMap_id_right]
  rw [← h', ← cancel_epi (eqToHom (C.objects_eq ⟨W⟩ ⟨U⟩).symm), eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, CategoryTheory.Functor.map_id]
  exact h

variable [CorrespondenceAdditivity D G] {C : CorrespondenceProductModel D G P E}
  {A : StandardSchemes P} {F : AdditiveTransferPresheaves D G}
  (M : SingularModel (D := D) (G := G) (P := P) (E := E) (C := C) (A := A) F)

/- The singular terms of a presheaf with transfers `F` are the presheaves `U ↦ F(Δᵐ × U)`. -/
private def singularTermIso (n : SimplexCategoryᵒᵖ) :
    (graphRestrictionFunctor D G).obj (M.object.obj n) ≅
      (suslin A (graphRestriction D G F.obj)).obj n :=
  NatIso.ofComponents
    (fun U => (M.degreeIso n).app (op ⟨U.unop⟩) ≪≫
      F.obj.mapIso (eqToIso (C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨U.unop⟩).symm).op)
    (fun {U V} f => by
      have h₁ := (M.degreeIso n).hom.naturality ((graphFunctor D G).map f.unop).op
      have h₂ := tensor_map_graph C (A.simplex.obj n.unop) f.unop
      have h₃ : (graphFunctor D G).map ((P.tensor.obj (A.simplex.obj n.unop)).map f.unop) ≫
          eqToHom (C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨U.unop⟩).symm =
          eqToHom (C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨V.unop⟩).symm ≫
            (C.tensor.obj ⟨A.simplex.obj n.unop⟩).map ((graphFunctor D G).map f.unop) := by
        rw [← cancel_mono (eqToHom (C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨U.unop⟩)),
          Category.assoc, Category.assoc, h₂]
        simp
      change (M.object.obj n).obj.map _ ≫ (M.degreeIso n).hom.app _ ≫ F.obj.map _ =
        ((M.degreeIso n).hom.app _ ≫ F.obj.map _) ≫ F.obj.map _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
      rw [Category.assoc, Category.assoc]
      congr 1
      refine (F.obj.map_comp _ _).symm.trans (Eq.trans ?_ (F.obj.map_comp _ _))
      exact congrArg (fun g => F.obj.map (Quiver.Hom.op g)) h₃.symm)

/- The simplicial presheaf of singular terms of `F` is `U ↦ F(Δᵐ × U)`. -/
private def singularPresheafIso :
    M.object ⋙ graphRestrictionFunctor D G ≅ suslin A (graphRestriction D G F.obj) :=
  NatIso.ofComponents (singularTermIso M) (fun {n m} a => by
    apply NatTrans.ext
    funext U
    have h₁ := congrArg (fun g => g.app (op ⟨U.unop⟩)) (M.map_eq a)
    have h₂ := tensor_map_app_graph C (A.simplex.map a.unop) U.unop
    have h₃ : (graphFunctor D G).map ((P.tensor.map (A.simplex.map a.unop)).app U.unop) ≫
        eqToHom (C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨U.unop⟩).symm =
        eqToHom (C.objects_eq ⟨A.simplex.obj m.unop⟩ ⟨U.unop⟩).symm ≫
          (C.tensor.map ((graphFunctor D G).map (A.simplex.map a.unop))).app ⟨U.unop⟩ := by
      rw [← cancel_mono (eqToHom (C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨U.unop⟩)),
        Category.assoc, Category.assoc, h₂]
      simp
    have h₄ : (M.object.map a).hom.app (op ⟨U.unop⟩) ≫ (M.degreeIso m).hom.app (op ⟨U.unop⟩) =
        (M.degreeIso n).hom.app (op ⟨U.unop⟩) ≫
          F.obj.map ((C.tensor.map ((graphFunctor D G).map (A.simplex.map a.unop))).app
            ⟨U.unop⟩).op := by
      have h₅ : (M.degreeIso n).inv.app (op ⟨U.unop⟩) ≫ (M.degreeIso n).hom.app (op ⟨U.unop⟩) =
          𝟙 _ := (M.degreeIso n).inv_hom_id_app _
      apply (cancel_epi ((M.degreeIso n).inv.app (op ⟨U.unop⟩))).1
      exact h₁.trans ((Category.id_comp _).symm.trans ((congrArg (· ≫ F.obj.map _) h₅.symm).trans
        (Category.assoc _ _ _)))
    change (M.object.map a).hom.app _ ≫ (M.degreeIso m).hom.app _ ≫ F.obj.map _ =
      ((M.degreeIso n).hom.app _ ≫ F.obj.map _) ≫ F.obj.map _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans ?_)
    rw [Category.assoc, Category.assoc]
    congr 1
    refine (F.obj.map_comp _ _).symm.trans (Eq.trans ?_ (F.obj.map_comp _ _))
    exact congrArg (fun g => F.obj.map (Quiver.Hom.op g)) h₃.symm)

/- The element of a singular term given by an element of `F(Δᵐ × U)`. -/
private def singularElement (n : SimplexCategoryᵒᵖ) (U : SmoothScheme k)
    (x : F.obj.obj (op ⟨P.obj (A.simplex.obj n.unop) U⟩)) : (M.object.obj n).obj.obj (op ⟨U⟩) :=
  (M.degreeIso n).inv.app (op ⟨U⟩)
    (F.obj.map (eqToHom (C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨U⟩)).op x)

private theorem singularPresheafIso_singularElement (n : SimplexCategoryᵒᵖ) (U : SmoothScheme k)
    (x : F.obj.obj (op ⟨P.obj (A.simplex.obj n.unop) U⟩)) :
    (((singularPresheafIso M).hom.app n).app (op U)) (singularElement M n U x) = x := by
  let e := C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨U⟩
  have h₁ : (M.degreeIso n).hom.app (op ⟨U⟩) (singularElement M n U x) =
      F.obj.map (eqToHom e).op x := (M.degreeIso n).inv_hom_id_app_apply _ _
  have h₂ : F.obj.map (eqToHom e.symm).op (F.obj.map (eqToHom e).op x) = x := by
    refine (F.obj.map_comp_apply _ _ x).symm.trans ?_
    have h₃ : (eqToHom e).op ≫ (eqToHom e.symm).op = 𝟙 _ := by
      rw [← op_comp, eqToHom_trans, eqToHom_refl]
      rfl
    exact (congrArg (fun g => F.obj.map g x) h₃).trans (F.obj.map_id_apply _ x)
  exact (congrArg (fun y => F.obj.map (eqToHom e.symm).op y) h₁).trans h₂

end SingularComplex

section Sheaves

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G}
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (S : TransferSheafificationModel D G)
  (T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E) (C := C) (A := A) (R := R))

/- The singular simplicial Nisnevich sheaf of the reduced torus with `q` coordinates. -/
private abbrev singularSheaf (q : ℕ) : SimplicialObject (NisModules (k := k)) :=
  singularNis (D := D) (G := G) (P := P) (E := E) (C := C) (A := A) (R := R) (S := S) T q

/- The singular simplicial sheaf of the reduced torus is the sheafification of the simplicial
presheaf `U ↦ F(Δᵐ × U)`. -/
private def singularIso (q : ℕ) :
    singularSheaf S T q ≅
      ((SimplicialObject.whiskering _ _).obj nisSheafify).obj (suslin A (reducedPresheaf T q)) :=
  Functor.isoWhiskerLeft (T.singular q).object S.underlyingIso ≪≫
    Functor.isoWhiskerRight (singularPresheafIso (T.singular q)) nisSheafify

private theorem singularIso_singularClass (q : ℕ) (n : SimplexCategoryᵒᵖ) (U : SmoothScheme k)
    (z : Cycles (P.obj (A.simplex.obj n.unop) U) (A.torus q)) :
    ((singularIso S T q).hom.app n).hom.app (op U) (singularClass (S := S) T q n U z) =
      (nisUnit ((suslin A (reducedPresheaf T q)).obj n)).app (op U)
        (reducedClass T (U := ⟨P.obj (A.simplex.obj n.unop) U⟩) z) := by
  have h₁ := congrArg (fun g => g.app (op U)) (S.unit_eq ((T.singular q).object.obj n))
  let x := singularElement (T.singular q) n U
    (reducedClass T (U := ⟨P.obj (A.simplex.obj n.unop) U⟩) z)
  have h₂ : (S.underlyingIso.app ((T.singular q).object.obj n)).hom.hom.app (op U)
      (singularClass (S := S) T q n U z) =
      (nisUnit (graphRestriction D G ((T.singular q).object.obj n).obj)).app (op U) x :=
    congrArg (fun g : (graphRestriction D G ((T.singular q).object.obj n).obj).obj (op U) ⟶ _ =>
      g x) h₁
  have h₃ := (sheafificationAdjunction (nisnevichTopology (k := k))
    (ModuleCat.{1} ℤ)).unit.naturality ((singularPresheafIso (T.singular q)).hom.app n)
  have h₄ := congrArg (fun g => g.app (op U) x) h₃
  refine (congrArg (fun y => ((nisSheafify.map
    ((singularPresheafIso (T.singular q)).hom.app n)).hom.app (op U)) y) h₂).trans ?_
  refine Eq.trans h₄.symm ?_
  exact congrArg (fun y => (nisUnit ((suslin A (reducedPresheaf T q)).obj n)).app (op U) y)
    (singularPresheafIso_singularElement (T.singular q) n U _)

/- The action of a permutation of the coordinates on the singular sheaves of the reduced
torus. -/
private def singularPerm {q : ℕ} (π : Equiv.Perm (Fin q)) :
    singularSheaf S T q ⟶ singularSheaf S T q :=
  (singularIso S T q).hom ≫
    ((SimplicialObject.whiskering _ _).obj nisSheafify).map (suslinMap A (permMap T π)) ≫
      (singularIso S T q).inv

/- The action of a permutation `π` of the coordinates on the singular simplicial Nisnevich sheaf of
the reduced torus sends the class of a finite correspondence `z` from `Δⁿ × U` to the torus to the
class of `z` followed by the morphism of tori given by `π`. -/
private theorem singularPerm_singularClass {q : ℕ} (π : Equiv.Perm (Fin q)) (n : SimplexCategoryᵒᵖ)
    (U : SmoothScheme k) (z : Cycles (P.obj (A.simplex.obj n.unop) U) (A.torus q)) :
    ((singularPerm S T π).app n).hom.app (op U) (singularClass (S := S) T q n U z) =
      singularClass (S := S) T q n U
        (composeCycles D z (graphCycle G (coordinateMap A π))) := by
  let 𝓖 := (suslin A (reducedPresheaf T q)).obj n
  let e := (singularIso S T q).app n
  let φ : 𝓖 ⟶ 𝓖 := (suslinMap A (permMap T π)).app n
  have h₁ : (nisSheafify.map φ).hom.app (op U) ((nisUnit 𝓖).app (op U)
      (reducedClass T (U := ⟨P.obj (A.simplex.obj n.unop) U⟩) z)) =
      (nisUnit 𝓖).app (op U) (φ.app (op U)
        (reducedClass T (U := ⟨P.obj (A.simplex.obj n.unop) U⟩) z)) :=
    congrArg (fun g => g.app (op U) (reducedClass T (U := ⟨P.obj (A.simplex.obj n.unop) U⟩) z))
      ((sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).unit.naturality
        φ).symm
  have h₂ : φ.app (op U) (reducedClass T (U := ⟨P.obj (A.simplex.obj n.unop) U⟩) z) =
      reducedClass T (U := ⟨P.obj (A.simplex.obj n.unop) U⟩)
        (composeCycles D z (graphCycle G (coordinateMap A π))) :=
    permMap_class T π (V := P.obj (A.simplex.obj n.unop) U) z
  change e.inv.hom.app (op U) ((nisSheafify.map φ).hom.app (op U)
    (e.hom.hom.app (op U) (singularClass (S := S) T q n U z))) = _
  refine (congrArg (fun y => e.inv.hom.app (op U) ((nisSheafify.map φ).hom.app (op U) y))
    (singularIso_singularClass S T q n U z)).trans ?_
  refine (congrArg (fun y => e.inv.hom.app (op U) y) (h₁.trans (congrArg _ h₂))).trans ?_
  refine (congrArg (fun y => e.inv.hom.app (op U) y)
    (singularIso_singularClass S T q n U _)).symm.trans ?_
  exact congrArg (fun g : (singularSheaf S T q).obj n ⟶ _ =>
    g.hom.app (op U) (singularClass (S := S) T q n U _)) e.hom_inv_id

/- **Permutations of the coordinates act by their signs up to homotopy.** Let `π` be a permutation
of the coordinates of a torus over a field. On the alternating complex of the singular simplicial
Nisnevich sheaf of the reduced torus, the action of `π` is chain homotopic to the multiplication by
the sign of `π`. -/
private theorem nonempty_homotopy_singularPerm {q : ℕ} (π : Equiv.Perm (Fin q)) :
    Nonempty (Homotopy ((AlgebraicTopology.alternatingFaceMapComplex (NisModules (k := k))).map
      (singularPerm S T π)) (((Equiv.Perm.sign π : ℤˣ) : ℤ) • 𝟙 _)) := by
  obtain ⟨h⟩ := nonempty_homotopy_perm T (nisSheafify (k := k)) π
  let a := (AlgebraicTopology.alternatingFaceMapComplex (NisModules (k := k))).map
    (singularIso S T q).hom
  let b := (AlgebraicTopology.alternatingFaceMapComplex (NisModules (k := k))).map
    (singularIso S T q).inv
  have hab : a ≫ b = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  refine ⟨(Homotopy.ofEq ?_).trans ((((h.compLeft a).compRight b)).trans (Homotopy.ofEq ?_))⟩
  · rw [singularPerm, Functor.map_comp, Functor.map_comp, Category.assoc]
  · rw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp, hab]

end Sheaves

end MathlibExt.AlgebraicGeometry.MotivicSingularPermutations

end

/-! ## Exchanging the factors of the product of two cycles

Suppose that finite correspondences over a field form a category whose composition is biadditive and
in which taking graphs is functorial. For cycles `z` and `w` on the same scheme with values in a
torus with `q` coordinates, the product of `w` and `z` is that of `z` and `w` followed by the
exchange of the two blocks of `q` coordinates of the torus with `q + q` coordinates.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicTateSymmetry

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels MotivicCycleProducts
open MotivicReducedTorusMaps MotivicCupSquare.Internal
open MotivicSuslinHomotopy
open WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted
open scoped Simplicial

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  {P : SmoothProductSystem k} {E : ExternalSystem P} {A : StandardSchemes P}

/- On the product of two tori of the same dimension, the map given by the exchange of the two blocks
of coordinates exchanges the two projections. -/
private theorem exchange_projections (J : TorusConcatenation A) (q : ℕ) :
    ((J.iso q q).hom ≫ coordinateMap A (finAddFlip : Fin (q + q) ≃ Fin (q + q)) ≫
        (J.iso q q).inv) ≫ (P.geometry (A.torus q) (A.torus q)).fst =
      (P.geometry (A.torus q) (A.torus q)).snd ∧
    ((J.iso q q).hom ≫ coordinateMap A (finAddFlip : Fin (q + q) ≃ Fin (q + q)) ≫
        (J.iso q q).inv) ≫ (P.geometry (A.torus q) (A.torus q)).snd =
      (P.geometry (A.torus q) (A.torus q)).fst := by
  have h₁ : (J.iso q q).inv ≫ (P.geometry (A.torus q) (A.torus q)).fst =
      torusMap A (J.firstRing q q) := Over.OverMorphism.ext (J.first_coordinate q q)
  have h₂ : (J.iso q q).inv ≫ (P.geometry (A.torus q) (A.torus q)).snd =
      torusMap A (J.secondRing q q) := Over.OverMorphism.ext (J.second_coordinate q q)
  have hr₁ : (coordinateRingMap (k := k) (finAddFlip : Fin (q + q) ≃ Fin (q + q))).comp
      (J.firstRing q q) = J.secondRing q q := by
    apply torusRing_algHom_ext
    intro v
    rw [AlgHom.comp_apply, J.first_monomial, J.second_monomial, coordinateRingMap_single]
    congr 1
    funext l
    induction l using Fin.addCases with
    | left l =>
      rw [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
    | right l =>
      rw [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_right, Fin.append_left]
  have hr₂ : (coordinateRingMap (k := k) (finAddFlip : Fin (q + q) ≃ Fin (q + q))).comp
      (J.secondRing q q) = J.firstRing q q := by
    apply torusRing_algHom_ext
    intro v
    rw [AlgHom.comp_apply, J.first_monomial, J.second_monomial, coordinateRingMap_single]
    congr 1
    funext l
    induction l using Fin.addCases with
    | left l =>
      rw [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
    | right l =>
      rw [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_right, Fin.append_left]
  constructor
  · rw [Category.assoc, Category.assoc, h₁, coordinateMap, torusMap_comp, hr₁, ← h₂,
      Iso.hom_inv_id_assoc]
  · rw [Category.assoc, Category.assoc, h₂, coordinateMap, torusMap_comp, hr₂, ← h₁,
      Iso.hom_inv_id_assoc]

private theorem smoothDiagonal_fst_eq_snd (U : SmoothScheme k) :
    smoothDiagonal P U ≫ (P.geometry U U).fst = smoothDiagonal P U ≫ (P.geometry U U).snd := by
  apply Over.OverMorphism.ext
  change (pullback.lift _ _ _ ≫ (P.geometry U U).iso.inv) ≫ (P.geometry U U).iso.hom ≫
    pullback.fst _ _ = (pullback.lift _ _ _ ≫ (P.geometry U U).iso.inv) ≫
      (P.geometry U U).iso.hom ≫ pullback.snd _ _
  rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst, Category.assoc,
    Iso.inv_hom_id_assoc, pullback.lift_snd]

private theorem torus_product_isIntegral (J : TorusConcatenation A) (q r : ℕ) :
    IsIntegral (P.obj (A.torus q) (A.torus r)).scheme.left := by
  have : IsIso (J.iso q r).inv.left := inferInstanceAs (IsIso (schemeFunctor.map (J.iso q r).inv))
  exact IsIntegral.of_isIso (J.iso q r).inv.left

/- Exchanging the factors of the product of two cycles exchanges the two blocks of
coordinates. -/
private theorem diagonalCycleProduct_swap [CorrespondenceLaws D G] (J : TorusConcatenation A)
    (q : ℕ) (U : SmoothScheme k) (z w : Cycles U (A.torus q)) :
    diagonalCycleProduct (D := D) (G := G) (E := E) J q q U w z =
      composeCycles D (diagonalCycleProduct (D := D) (G := G) (E := E) J q q U z w)
        (graphCycle G (coordinateMap A (finAddFlip : Fin (q + q) ≃ Fin (q + q)))) := by
  have : IsIntegral (P.obj (A.torus q) (A.torus q)).scheme.left :=
    torus_product_isIntegral J q q
  have h := composeCycles_externalCycles_swap E D G _ (smoothDiagonal_fst_eq_snd U) _
    (exchange_projections J q).1 (exchange_projections J q).2 z w
  unfold diagonalCycleProduct
  rw [← CorrespondenceLaws.assoc (D := D) (G := G), h,
    CorrespondenceLaws.assoc (D := D) (G := G) _ _ _ _ _ _ (graphCycle G (J.iso q q).hom),
    ← CorrespondenceLaws.graph_comp (D := D) (G := G)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [CorrespondenceLaws.graph_comp (D := D) (G := G)]
  simp only [CorrespondenceLaws.assoc (D := D) (G := G)]

end MathlibExt.AlgebraicGeometry.MotivicTateSymmetry

end

/-! ## The results used in other modules -/

section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.Opposite
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels MotivicCycleProducts
open MotivicReducedTorusMaps MotivicSingularPermutations MotivicTateSymmetry

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G}
  (T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E) (C := C) (A := A) (R := R))

-- Every section over `U` of the reduced torus is the class of a finite correspondence from `U` to
-- the torus.
public theorem torusClass_surjective (q : ℕ) (U : SmoothScheme k) :
    Function.Surjective (torusClass T q U) :=
  fun x => reducedClass_surjective T (U := ⟨U⟩) x

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (S : TransferSheafificationModel D G)

-- The singular simplicial sheaf of the reduced torus with `q + q` coordinates has an endomorphism
-- which exchanges the two factors of the classes of products of cycles and which, on the
-- alternating complex, is chain homotopic to the sign of the exchange of the two blocks of `q`
-- coordinates.
public theorem exists_exchange_homotopic_sign (J : TorusConcatenation A) (q : ℕ) :
    ∃ φ : singularNis D G P E C A R S T (q + q) ⟶ singularNis D G P E C A R S T (q + q),
      (∀ (n : SimplexCategoryᵒᵖ) (U : SmoothScheme k)
        (z w : Cycles (P.obj (A.simplex.obj n.unop) U) (A.torus q)),
        (φ.app n).hom.app (op U) (singularClass (S := S) T (q + q) n U
            (diagonalCycleProduct (D := D) (G := G) (E := E) J q q _ z w)) =
          singularClass (S := S) T (q + q) n U
            (diagonalCycleProduct (D := D) (G := G) (E := E) J q q _ w z)) ∧
      Nonempty (Homotopy
        ((AlgebraicTopology.alternatingFaceMapComplex (NisModules (k := k))).map φ)
        (((Equiv.Perm.sign (finAddFlip : Equiv.Perm (Fin (q + q))) : ℤˣ) : ℤ) • 𝟙 _)) := by
  refine ⟨singularPerm S T finAddFlip, fun n U z w => ?_, nonempty_homotopy_singularPerm S T _⟩
  rw [singularPerm_singularClass, diagonalCycleProduct_swap J q _ z w]

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

end

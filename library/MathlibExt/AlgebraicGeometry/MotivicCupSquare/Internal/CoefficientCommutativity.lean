/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.TotalSwap
import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.BlockExchange
import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.TorusPermutations
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# The products of motivic complexes are commutative up to homotopy

Suppose that the tensor product of Nisnevich sheaves is additive in both variables, and let `A(q)`
be the motivic complex of integer weight `q` over a field with coefficients in an abelian group `A`.
For a symmetric bilinear map `A ⊗ A ⟶ A'`, the product `A(q) ⊗ A(q) ⟶ A'(2q)`, preceded by the
exchange of the two factors with its Koszul sign, is chain homotopic to the product itself.

The exchange of the factors of the tensor product of Nisnevich sheaves is determined by its values
on tensors of sections, and it is compatible with the shuffle map and with the external products of
cycles, up to a permutation of the coordinates of a torus, which acts by a sign up to homotopy.
-/

set_option autoImplicit false

/-! ## Local generators of Nisnevich sheaves of modules

A family of sets of sections of a Nisnevich sheaf of abelian groups, stable under restriction,
generates the sheaf when every section is, locally for the Nisnevich topology, a sum of members
of the family and of their opposites. Two morphisms of sheaves which agree on such a family are
equal. The sections of a presheaf generate its sheafification.
-/

section

namespace MathlibExt.AlgebraicGeometry.NisnevichSheafGenerators

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open FiniteTransferCycleModels NisnevichTransferModels

private theorem wEqualsLocallyBijective_int {V : Type 1} [Category.{0} V]
    (J : GrothendieckTopology V)
    [HasSheafify J (ModuleCat.{1} ℤ)] : J.WEqualsLocallyBijective (ModuleCat.{1} ℤ) := by
  let : HasLimits (ModuleCat.{1} ℤ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  let : PreservesColimitsOfSize.{1, 1} (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{1, 0, 1, 1} ℤ
  let : PreservesFilteredColimits (forget (ModuleCat.{1} ℤ)) :=
    comp_preservesFilteredColimits.{1, 1} (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})
      (forget AddCommGrpCat.{1})
  have : J.HasSheafCompose (forget (ModuleCat.{1} ℤ)) := inferInstance
  have : J.PreservesSheafification (forget (ModuleCat.{1} ℤ)) := inferInstance
  infer_instance

private theorem isSeparated_int {V : Type 1} [Category.{0} V] (J : GrothendieckTopology V)
    (F : Sheaf J (ModuleCat.{1} ℤ)) : Presheaf.IsSeparated J F.obj := by
  let : HasLimits (ModuleCat.{1} ℤ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  exact Sheaf.isSeparated F

variable {k : Type} [Field k]

/- A family of sets `S(U)` of sections of a Nisnevich sheaf of abelian groups `F` is stable when
the restrictions of its members are members of it. -/
private def IsStable (F : NisModules (k := k)) (S : ∀ U, Set (F.obj.obj U)) : Prop :=
  ∀ ⦃U V : (SmoothScheme k)ᵒᵖ⦄ (f : U ⟶ V) (x : F.obj.obj U), x ∈ S U → F.obj.map f x ∈ S V

variable {F G : NisModules (k := k)}

private theorem IsStable.closure {S : ∀ U, Set (F.obj.obj U)} (hS : IsStable F S)
    {U V : (SmoothScheme k)ᵒᵖ} (f : U ⟶ V) {x : F.obj.obj U}
    (hx : x ∈ AddSubgroup.closure (S U)) : F.obj.map f x ∈ AddSubgroup.closure (S V) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact AddSubgroup.subset_closure (hS f x hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/- For a stable family `S` of sets of sections of a Nisnevich sheaf of abelian groups `F` and a
section `x` of `F` over `U`, the sieve of the morphisms `V ⟶ U` along which `x` becomes a sum of
members of `S(V)` and of their opposites. -/
private def generatedSieve {S : ∀ U, Set (F.obj.obj U)} (hS : IsStable F S) {U : SmoothScheme k}
    (x : F.obj.obj (op U)) : Sieve U where
  arrows V f := F.obj.map f.op x ∈ AddSubgroup.closure (S (op V))
  downward_closed {V W f} hf g := by
    have h := hS.closure g.op hf
    rwa [← F.obj.map_comp_apply] at h

private theorem generatedSieve_pullback {S : ∀ U, Set (F.obj.obj U)} (hS : IsStable F S)
    {U V : SmoothScheme k} (x : F.obj.obj (op U)) (f : V ⟶ U) :
    generatedSieve hS (F.obj.map f.op x) = (generatedSieve hS x).pullback f := by
  ext W g
  change F.obj.map g.op (F.obj.map f.op x) ∈ _ ↔ F.obj.map (g ≫ f).op x ∈ _
  rw [← F.obj.map_comp_apply]
  rfl

/- A family of sets of sections generates a Nisnevich sheaf of abelian groups when it is stable
under restriction and every section is, locally for the Nisnevich topology, a sum of members of the
family and of their opposites. -/
private structure Generates (F : NisModules (k := k)) (S : ∀ U, Set (F.obj.obj U)) : Prop where
  /- The restrictions of the members of the family are members of the family. -/
  stable : IsStable F S
  /- Every section is, locally for the Nisnevich topology, a sum of members of the family and of
  their opposites. -/
  covering : ∀ (U : SmoothScheme k) (x : F.obj.obj (op U)),
    generatedSieve stable x ∈ nisnevichTopology U

/- The family of all sections of a Nisnevich sheaf of abelian groups generates it. -/
private theorem generates_univ (F : NisModules (k := k)) : Generates F (fun _ => Set.univ) where
  stable _ _ _ _ _ := trivial
  covering U _ := (nisnevichTopology (k := k)).superset_covering (S := ⊤)
    (fun _ _ _ => AddSubgroup.subset_closure trivial) ((nisnevichTopology (k := k)).top_mem U)

/- Let `S` be a family of sets of sections which generates a Nisnevich sheaf of abelian groups `F`:
it is stable under restriction, and every section of `F` is locally a sum of members of `S` and of
their opposites. Two morphisms from `F` which agree on the members of `S` are equal. -/
private theorem Generates.hom_ext {S : ∀ U, Set (F.obj.obj U)} (hS : Generates F S) {f g : F ⟶ G}
    (h : ∀ U, ∀ x ∈ S U, f.hom.app U x = g.hom.app U x) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine isSeparated_int _ G U.unop _ (hS.covering U.unop x) _ _ fun V a ha => ?_
  have h₁ (f : F ⟶ G) : G.obj.map a.op (f.hom.app U x) = f.hom.app (op V) (F.obj.map a.op x) :=
    (f.hom.naturality_apply a.op x).symm
  have h₂ : ∀ y ∈ AddSubgroup.closure (S (op V)), f.hom.app (op V) y = g.hom.app (op V) y := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact h _ y hy
    | zero => rw [map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
    | neg y _ hy => rw [map_neg, map_neg, hy]
  exact (h₁ f).trans ((h₂ _ ha).trans (h₁ g).symm)

/- Let `S` be a family of sets of sections which generates a Nisnevich sheaf of abelian groups, and
let `S'` be a family which is stable under restriction. If every member of `S` is, locally for the
Nisnevich topology, a sum of members of `S'` and of their opposites, then `S'` generates the sheaf.
-/
private theorem Generates.trans {S S' : ∀ U, Set (F.obj.obj U)} (hS : Generates F S)
    (hS' : IsStable F S')
    (h : ∀ (U : SmoothScheme k), ∀ x ∈ S (op U), generatedSieve hS' x ∈ nisnevichTopology U) :
    Generates F S' := by
  refine ⟨hS', fun U x => ?_⟩
  refine (nisnevichTopology (k := k)).transitive (hS.covering U x) _ fun V f hf => ?_
  rw [← generatedSieve_pullback]
  have h₁ : F.obj.map f.op x ∈ AddSubgroup.closure (S (op V)) := hf
  generalize F.obj.map f.op x = y at h₁ ⊢
  induction h₁ using AddSubgroup.closure_induction with
  | mem y hy => exact h V y hy
  | zero =>
    refine (nisnevichTopology (k := k)).superset_covering (S := ⊤) (fun W g _ => ?_)
      ((nisnevichTopology (k := k)).top_mem V)
    change F.obj.map g.op 0 ∈ _
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    refine (nisnevichTopology (k := k)).superset_covering (fun W g hg => ?_)
      ((nisnevichTopology (k := k)).intersection_covering hy hz)
    change F.obj.map g.op (y + z) ∈ _
    rw [map_add]
    exact add_mem hg.1 hg.2
  | neg y _ hy =>
    refine (nisnevichTopology (k := k)).superset_covering (fun W g hg => ?_) hy
    change F.obj.map g.op (-y) ∈ _
    rw [map_neg]
    exact neg_mem hg

/- Let `e : F ≅ G` be an isomorphism of Nisnevich sheaves of abelian groups, and let `S` be a
family of sets of sections which generates `F`. Every family of sets of sections of `G` which is
stable under restriction and contains the images of the members of `S` generates `G`. -/
private theorem Generates.of_iso {S : ∀ U, Set (F.obj.obj U)} (hS : Generates F S) (e : F ≅ G)
    {S' : ∀ U, Set (G.obj.obj U)} (hS' : IsStable G S')
    (h : ∀ U, ∀ x ∈ S U, e.hom.hom.app U x ∈ S' U) : Generates G S' := by
  refine ⟨hS', fun U x => ?_⟩
  refine (nisnevichTopology (k := k)).superset_covering (fun V f hf => ?_)
    (hS.covering U (e.inv.hom.app (op U) x))
  have h₁ : F.obj.map f.op (e.inv.hom.app (op U) x) ∈ AddSubgroup.closure (S (op V)) := hf
  have h₂ : G.obj.map f.op x =
      e.hom.hom.app (op V) (F.obj.map f.op (e.inv.hom.app (op U) x)) := by
    have h₃ : e.hom.hom.app (op U) (e.inv.hom.app (op U) x) = x :=
      congrArg (fun g : G ⟶ G => g.hom.app (op U) x) e.inv_hom_id
    exact ((congrArg (fun y => G.obj.map f.op y) h₃).symm.trans
      (e.hom.hom.naturality_apply f.op _).symm)
  change G.obj.map f.op x ∈ _
  rw [h₂]
  generalize F.obj.map f.op (e.inv.hom.app (op U) x) = y at h₁ ⊢
  induction h₁ using AddSubgroup.closure_induction with
  | mem y hy => exact AddSubgroup.subset_closure (h _ y hy)
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]

/- The Nisnevich sheafification of presheaves of abelian groups on smooth schemes over a field. -/
private noncomputable abbrev nisSheafify :
    ((SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ) ⥤ NisModules (k := k) :=
  presheafToSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)

/- The canonical map from a presheaf of abelian groups on smooth schemes over a field to its
Nisnevich sheafification. -/
private noncomputable abbrev nisUnit (𝓖 : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ) :
    𝓖 ⟶ (nisSheafify.obj 𝓖).obj :=
  (sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).unit.app 𝓖

/- Let `S` be a family of sets of sections of a presheaf of abelian groups `𝓖` on smooth schemes
over a field, which is stable under restriction and such that `S(U)` generates the group `𝓖(U)` for
every `U`. Then the images of the members of `S` generate the Nisnevich sheafification of `𝓖`. -/
private theorem generates_nisUnit {𝓖 : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ}
    {S : ∀ U, Set (𝓖.obj U)}
    (hS : ∀ ⦃U V : (SmoothScheme k)ᵒᵖ⦄ (f : U ⟶ V) (x : 𝓖.obj U), x ∈ S U → 𝓖.map f x ∈ S V)
    (h : ∀ U, AddSubgroup.closure (S U) = ⊤) :
    Generates (nisSheafify.obj 𝓖) (fun U => (nisUnit 𝓖).app U '' S U) := by
  have hst : IsStable (nisSheafify.obj 𝓖) (fun U => (nisUnit 𝓖).app U '' S U) := by
    rintro U V f _ ⟨x, hx, rfl⟩
    exact ⟨𝓖.map f x, hS f x hx, (nisUnit 𝓖).naturality_apply f x⟩
  refine ⟨hst, fun U x => ?_⟩
  have := wEqualsLocallyBijective_int (nisnevichTopology (k := k))
  have hs : Presheaf.IsLocallySurjective (nisnevichTopology (k := k)) (nisUnit 𝓖) :=
    inferInstanceAs (Presheaf.IsLocallySurjective (nisnevichTopology (k := k))
      (toSheafify (nisnevichTopology (k := k)) 𝓖))
  refine (nisnevichTopology (k := k)).superset_covering (fun V f hf => ?_)
    (Presheaf.imageSieve_mem (nisnevichTopology (k := k)) (nisUnit 𝓖) x)
  obtain ⟨y, hy⟩ := hf
  change (nisSheafify.obj 𝓖).obj.map f.op x ∈ _
  have hy' : (nisUnit 𝓖).app (op V) y = (nisSheafify.obj 𝓖).obj.map f.op x := hy
  rw [← hy']
  have hy₁ : y ∈ AddSubgroup.closure (S (op V)) := by rw [h]; trivial
  clear hy hy'
  induction hy₁ using AddSubgroup.closure_induction with
  | mem y hy => exact AddSubgroup.subset_closure ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

end MathlibExt.AlgebraicGeometry.NisnevichSheafGenerators

end

/-! ## The symmetry of the tensor product of Nisnevich sheaves

The tensor product of Nisnevich sheaves of abelian groups on smooth schemes over a field is
generated by the tensors of sections, and it suffices to take the sections in generating families
of the two sheaves. The exchange of the two factors is a natural isomorphism, which sends the
tensor of `x` and `y` to that of `y` and `x`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicTensorSwap

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicCycleProducts NisnevichSheafGenerators

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k)

/- The tensor of a section of `F` and of a section of `H` over the same scheme, as a biadditive map
with values in the sections of the presheaf tensor product of the two sheaves. -/
private def presheafTensor (F H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ) :
    F.obj.obj U →+ H.obj.obj U →+ (N.presheaf F H).obj U :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => (N.termIso F H U).inv (TensorProduct.tmul ℤ x y))
    (fun y y' => by rw [TensorProduct.tmul_add, map_add]))
    (fun x x' => by
      ext1 y
      change (N.termIso F H U).inv (TensorProduct.tmul ℤ (x + x') y) = _
      rw [TensorProduct.add_tmul, map_add]
      rfl)

private theorem presheafTensor_restrict (F H : NisModules (k := k)) {U V : (SmoothScheme k)ᵒᵖ}
    (a : U ⟶ V)
    (x : F.obj.obj U) (y : H.obj.obj U) :
    (N.presheaf F H).map a (presheafTensor N F H U x y) =
      presheafTensor N F H V (F.obj.map a x) (H.obj.map a y) :=
  ((N.termIso F H V).hom_inv_id_apply _).symm.trans
    (congrArg (fun t => (N.termIso F H V).inv t) (N.presheaf_action F H U V a x y))

private theorem closure_presheafTensor (F H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ) :
    AddSubgroup.closure (Set.range fun p : F.obj.obj U × H.obj.obj U =>
      presheafTensor N F H U p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  rintro t -
  have ht : t = (N.termIso F H U).inv ((N.termIso F H U).hom t) :=
    ((N.termIso F H U).hom_inv_id_apply t).symm
  rw [ht]
  generalize (N.termIso F H U).hom t = s
  induction s using TensorProduct.inductionOn with
  | tmul x y => exact AddSubgroup.subset_closure ⟨(x, y), rfl⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

private theorem tensorElement_eq (F H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ)
    (x : F.obj.obj U) (y : H.obj.obj U) :
    tensorElement N F H U x y = (N.objectIso F H).inv.hom.app U
      ((nisUnit (N.presheaf F H)).app U (presheafTensor N F H U x y)) := rfl

/- The tensor of a section of `F` and of a section of `H` over the same scheme, as a biadditive map
with values in the sections of the tensor product of the two Nisnevich sheaves. -/
private def tensorHom (F H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ) :
    F.obj.obj U →+ H.obj.obj U →+ ((N.functor.obj F).obj H).obj.obj U :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => tensorElement N F H U x y)
    (fun y y' => by rw [tensorElement_eq, map_add, map_add, map_add]; rfl))
    (fun x x' => by
      ext1 y
      change tensorElement N F H U (x + x') y = _
      rw [tensorElement_eq, map_add, AddMonoidHom.add_apply, map_add, map_add]
      rfl)

/- The biadditive map given by the tensor product of two Nisnevich sheaves sends two sections `x`
and `y` to their tensor. -/
private theorem tensorHom_apply (F H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ)
    (x : F.obj.obj U) (y : H.obj.obj U) :
    tensorHom N F H U x y = tensorElement N F H U x y := rfl

/- For Nisnevich sheaves of abelian groups `F` and `H`, the restriction along a morphism of smooth
schemes of the tensor of a section `x` of `F` and of a section `y` of `H` is the tensor of the
restrictions of `x` and `y`. -/
private theorem tensorElement_restrict (F H : NisModules (k := k)) {U V : (SmoothScheme k)ᵒᵖ}
    (a : U ⟶ V)
    (x : F.obj.obj U) (y : H.obj.obj U) :
    ((N.functor.obj F).obj H).obj.map a (tensorElement N F H U x y) =
      tensorElement N F H V (F.obj.map a x) (H.obj.map a y) := by
  rw [tensorElement_eq, tensorElement_eq, ← presheafTensor_restrict]
  refine ((N.objectIso F H).inv.hom.naturality_apply a _).symm.trans ?_
  exact congrArg _ ((nisUnit (N.presheaf F H)).naturality_apply a _).symm

/- The value of the tensor product of two morphisms on the tensor of two sections. -/
private theorem map_tensorElement {F F' H H' : NisModules (k := k)} (f : F ⟶ F') (h : H ⟶ H')
    (U : (SmoothScheme k)ᵒᵖ) (x : F.obj.obj U) (y : H.obj.obj U) :
    ((N.functor.map f).app H ≫ (N.functor.obj F').map h).hom.app U (tensorElement N F H U x y) =
      tensorElement N F' H' U (f.hom.app U x) (h.hom.app U y) := by
  have h₁ : (N.functor.map f).app H ≫ (N.functor.obj F').map h =
      (N.objectIso F H).hom ≫ nisSheafify.map (N.rawMap F F' H H' f h) ≫
        (N.objectIso F' H').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact N.map_eq F F' H H' f h
  have h₂ : (N.objectIso F H).hom.hom.app U (tensorElement N F H U x y) =
      (nisUnit (N.presheaf F H)).app U (presheafTensor N F H U x y) :=
    congrArg (fun g : nisSheafify.obj (N.presheaf F H) ⟶ _ =>
      g.hom.app U ((nisUnit (N.presheaf F H)).app U (presheafTensor N F H U x y)))
      (N.objectIso F H).inv_hom_id
  have h₃ : (nisSheafify.map (N.rawMap F F' H H' f h)).hom.app U
      ((nisUnit (N.presheaf F H)).app U (presheafTensor N F H U x y)) =
      (nisUnit (N.presheaf F' H')).app U ((N.rawMap F F' H H' f h).app U
        (presheafTensor N F H U x y)) :=
    congrArg (fun g => g.app U (presheafTensor N F H U x y))
      ((sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).unit.naturality
        (N.rawMap F F' H H' f h)).symm
  have h₄ : (N.rawMap F F' H H' f h).app U (presheafTensor N F H U x y) =
      presheafTensor N F' H' U (f.hom.app U x) (h.hom.app U y) :=
    ((N.termIso F' H' U).hom_inv_id_apply _).symm.trans
      (congrArg (fun t => (N.termIso F' H' U).inv t) (N.rawMap_eq F F' H H' f h U x y))
  rw [h₁]
  change (N.objectIso F' H').inv.hom.app U ((nisSheafify.map (N.rawMap F F' H H' f h)).hom.app U
    ((N.objectIso F H).hom.hom.app U (tensorElement N F H U x y))) = _
  rw [h₂, h₃, h₄, tensorElement_eq]

/- Let `F` and `H` be Nisnevich sheaves of abelian groups on smooth schemes over a field, generated
by families `S` and `S'` of sets of sections. Then the tensor product of `F` and `H` is generated by
the tensors of a member of `S` and of a member of `S'` over the same scheme. -/
private theorem generates_tensor {F H : NisModules (k := k)} {S : ∀ U, Set (F.obj.obj U)}
    {S' : ∀ U, Set (H.obj.obj U)} (hS : Generates F S) (hS' : Generates H S') :
    Generates ((N.functor.obj F).obj H)
      (fun U => {t | ∃ x ∈ S U, ∃ y ∈ S' U, tensorElement N F H U x y = t}) := by
  have hall : Generates ((N.functor.obj F).obj H)
      (fun U => {t | ∃ x y, tensorElement N F H U x y = t}) := by
    refine (generates_nisUnit (𝓖 := N.presheaf F H) (S := fun U => Set.range
      fun p : F.obj.obj U × H.obj.obj U => presheafTensor N F H U p.1 p.2) ?_
        (closure_presheafTensor N F H)).of_iso (N.objectIso F H).symm ?_ ?_
    · rintro U V f _ ⟨p, rfl⟩
      exact ⟨(F.obj.map f p.1, H.obj.map f p.2), (presheafTensor_restrict N F H f _ _).symm⟩
    · rintro U V f _ ⟨x, y, rfl⟩
      exact ⟨_, _, (tensorElement_restrict N F H f x y).symm⟩
    · rintro U _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
  have hst : IsStable ((N.functor.obj F).obj H)
      (fun U => {t | ∃ x ∈ S U, ∃ y ∈ S' U, tensorElement N F H U x y = t}) := by
    rintro U V f _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, hS.stable f x hx, _, hS'.stable f y hy, (tensorElement_restrict N F H f x y).symm⟩
  refine hall.trans hst ?_
  rintro U _ ⟨x, y, rfl⟩
  refine (nisnevichTopology (k := k)).superset_covering (fun V f hf => ?_)
    ((nisnevichTopology (k := k)).intersection_covering (hS.covering U x) (hS'.covering U y))
  change ((N.functor.obj F).obj H).obj.map f.op _ ∈ _
  rw [tensorElement_restrict]
  have h₁ : F.obj.map f.op x ∈ AddSubgroup.closure (S (op V)) := hf.1
  have h₂ : H.obj.map f.op y ∈ AddSubgroup.closure (S' (op V)) := hf.2
  generalize F.obj.map f.op x = a at h₁ ⊢
  generalize H.obj.map f.op y = b at h₂ ⊢
  rw [← tensorHom_apply]
  induction h₁ using AddSubgroup.closure_induction with
  | mem a ha =>
    induction h₂ using AddSubgroup.closure_induction with
    | mem b hb => exact AddSubgroup.subset_closure ⟨a, ha, b, hb, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add b c _ _ hb hc => rw [map_add]; exact add_mem hb hc
    | neg b _ hb => rw [map_neg]; exact neg_mem hb
  | zero => rw [map_zero, AddMonoidHom.zero_apply]; exact zero_mem _
  | add a c _ _ ha hc => rw [map_add, AddMonoidHom.add_apply]; exact add_mem ha hc
  | neg a _ ha => rw [map_neg, AddMonoidHom.neg_apply]; exact neg_mem ha

/- Morphisms from a tensor product which agree on the tensors of sections are equal. -/
private theorem tensor_hom_ext {F H K : NisModules (k := k)} {f g : (N.functor.obj F).obj H ⟶ K}
    (h : ∀ U (x : F.obj.obj U) (y : H.obj.obj U), f.hom.app U (tensorElement N F H U x y) =
      g.hom.app U (tensorElement N F H U x y)) : f = g := by
  refine (generates_tensor N (generates_univ F) (generates_univ H)).hom_ext ?_
  rintro U _ ⟨x, -, y, -, rfl⟩
  exact h U x y

/-! ### The exchange of the two factors -/

section

-- The symmetry of the tensor product is linear for its own module structure over the integers.
attribute [-instance] AddCommGroup.toIntModule

/- The symmetry of the tensor product of two abelian groups, as an additive map. -/
private def commAddHom (M M' : ModuleCat.{1} ℤ) : TensorProduct ℤ M M' →+ TensorProduct ℤ M' M :=
  (TensorProduct.comm ℤ M M').toAddEquiv.toAddMonoidHom

end

/- The symmetry of the tensor product of two abelian groups, as a morphism of modules. -/
private def commHom (M M' : ModuleCat.{1} ℤ) :
    ModuleCat.of ℤ (TensorProduct ℤ M M') ⟶ ModuleCat.of ℤ (TensorProduct ℤ M' M) :=
  ModuleCat.ofHom (commAddHom M M').toIntLinearMap

/- The exchange of the two factors of the presheaf tensor product of two Nisnevich sheaves of
abelian groups. -/
private def presheafSwap (F H : NisModules (k := k)) : N.presheaf F H ⟶ N.presheaf H F where
  app U := (N.termIso F H U).hom ≫
    commHom (F.obj.obj U) (H.obj.obj U) ≫ (N.termIso H F U).inv
  naturality U V f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    have hU (V : (SmoothScheme k)ᵒᵖ) (x : F.obj.obj V) (y : H.obj.obj V) :
        ((N.termIso F H V).hom ≫ commHom (F.obj.obj V) (H.obj.obj V) ≫
          (N.termIso H F V).inv) (presheafTensor N F H V x y) = presheafTensor N H F V y x := by
      have h : (N.termIso F H V).hom (presheafTensor N F H V x y) = TensorProduct.tmul ℤ x y :=
        (N.termIso F H V).inv_hom_id_apply _
      exact congrArg (fun s => (N.termIso H F V).inv
        (commHom (F.obj.obj V) (H.obj.obj V) s)) h
    have ht : t ∈ AddSubgroup.closure (Set.range fun p : F.obj.obj U × H.obj.obj U =>
        presheafTensor N F H U p.1 p.2) := by rw [closure_presheafTensor]; trivial
    change (_ ≫ _ ≫ _ : (N.presheaf F H).obj V ⟶ _) ((N.presheaf F H).map f t) =
      (N.presheaf H F).map f ((_ ≫ _ ≫ _ : (N.presheaf F H).obj U ⟶ _) t)
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      obtain ⟨p, rfl⟩ := ht
      rw [presheafTensor_restrict, hU, hU, presheafTensor_restrict]
    | zero => simp only [map_zero]
    | add s t _ _ hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
    | neg t _ ht => rw [map_neg, map_neg, map_neg, map_neg, ht]

private theorem presheafSwap_presheafTensor (F H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ)
    (x : F.obj.obj U) (y : H.obj.obj U) :
    (presheafSwap N F H).app U (presheafTensor N F H U x y) = presheafTensor N H F U y x := by
  have h : (N.termIso F H U).hom (presheafTensor N F H U x y) = TensorProduct.tmul ℤ x y :=
    (N.termIso F H U).inv_hom_id_apply _
  exact congrArg (fun s => (N.termIso H F U).inv
    (commHom (F.obj.obj U) (H.obj.obj U) s)) h

/- The exchange of the two factors `F ⊗ H ⟶ H ⊗ F` of the tensor product of two Nisnevich sheaves
of abelian groups. -/
private def swapMap (F H : NisModules (k := k)) :
    (N.functor.obj F).obj H ⟶ (N.functor.obj H).obj F :=
  (N.objectIso F H).hom ≫ nisSheafify.map (presheafSwap N F H) ≫ (N.objectIso H F).inv

/- For Nisnevich sheaves of abelian groups `F` and `H` on smooth schemes over a field, the exchange
of the two factors `F ⊗ H ⟶ H ⊗ F` sends the tensor of a section `x` of `F` and of a section `y` of
`H` to the tensor of `y` and `x`. -/
private theorem swapMap_tensorElement (F H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ)
    (x : F.obj.obj U) (y : H.obj.obj U) :
    (swapMap N F H).hom.app U (tensorElement N F H U x y) = tensorElement N H F U y x := by
  have h₂ : (N.objectIso F H).hom.hom.app U (tensorElement N F H U x y) =
      (nisUnit (N.presheaf F H)).app U (presheafTensor N F H U x y) :=
    congrArg (fun g : nisSheafify.obj (N.presheaf F H) ⟶ _ =>
      g.hom.app U ((nisUnit (N.presheaf F H)).app U (presheafTensor N F H U x y)))
      (N.objectIso F H).inv_hom_id
  have h₃ : (nisSheafify.map (presheafSwap N F H)).hom.app U
      ((nisUnit (N.presheaf F H)).app U (presheafTensor N F H U x y)) =
      (nisUnit (N.presheaf H F)).app U ((presheafSwap N F H).app U
        (presheafTensor N F H U x y)) :=
    congrArg (fun g => g.app U (presheafTensor N F H U x y))
      ((sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).unit.naturality
        (presheafSwap N F H)).symm
  change (N.objectIso H F).inv.hom.app U ((nisSheafify.map (presheafSwap N F H)).hom.app U
    ((N.objectIso F H).hom.hom.app U (tensorElement N F H U x y))) = _
  rw [h₂, h₃, presheafSwap_presheafTensor, tensorElement_eq]

/- For Nisnevich sheaves of abelian groups `F` and `H`, the exchange of the factors `F ⊗ H ⟶ H ⊗ F`
followed by the exchange `H ⊗ F ⟶ F ⊗ H` is the identity. -/
private theorem swapMap_swapMap (F H : NisModules (k := k)) :
    swapMap N F H ≫ swapMap N H F = 𝟙 _ := by
  apply tensor_hom_ext
  intro U x y
  change (swapMap N H F).hom.app U ((swapMap N F H).hom.app U (tensorElement N F H U x y)) = _
  rw [swapMap_tensorElement, swapMap_tensorElement]
  rfl

/- Let `f : F ⟶ F'` be a morphism of Nisnevich sheaves of abelian groups. The induced map
`F ⊗ H ⟶ F' ⊗ H` sends the tensor of a section `x` of `F` and of a section `y` of `H` to the tensor
of `f(x)` and `y`. -/
private theorem functor_map_app_tensorElement {F F' : NisModules (k := k)} (f : F ⟶ F')
    (H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ) (x : F.obj.obj U) (y : H.obj.obj U) :
    ((N.functor.map f).app H).hom.app U (tensorElement N F H U x y) =
      tensorElement N F' H U (f.hom.app U x) y := by
  have h := map_tensorElement N f (𝟙 H) U x y
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

private theorem functor_obj_map_tensorElement (F : NisModules (k := k)) {H H' : NisModules (k := k)}
    (h : H ⟶ H') (U : (SmoothScheme k)ᵒᵖ) (x : F.obj.obj U) (y : H.obj.obj U) :
    ((N.functor.obj F).map h).hom.app U (tensorElement N F H U x y) =
      tensorElement N F H' U x (h.hom.app U y) := by
  have h' := map_tensorElement N (𝟙 F) h U x y
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h'
  exact h'

/- The exchange of the two factors `F ⊗ H ⟶ H ⊗ F` of the tensor product of Nisnevich sheaves of
abelian groups, as a natural transformation in both variables. -/
private def swapNat : N.functor ⟶ N.functor.flip where
  app F :=
    { app := fun H => swapMap N F H
      naturality := fun H H' h => by
        apply tensor_hom_ext
        intro U x y
        change (swapMap N F H').hom.app U (((N.functor.obj F).map h).hom.app U
          (tensorElement N F H U x y)) = ((N.functor.map h).app F).hom.app U
            ((swapMap N F H).hom.app U (tensorElement N F H U x y))
        rw [functor_obj_map_tensorElement, swapMap_tensorElement, swapMap_tensorElement,
          functor_map_app_tensorElement] }
  naturality F F' f := by
    ext1
    funext H
    apply tensor_hom_ext
    intro U x y
    change (swapMap N F' H).hom.app U (((N.functor.map f).app H).hom.app U
      (tensorElement N F H U x y)) = ((N.functor.obj H).map f).hom.app U
        ((swapMap N F H).hom.app U (tensorElement N F H U x y))
    rw [functor_map_app_tensorElement, swapMap_tensorElement, swapMap_tensorElement,
      functor_obj_map_tensorElement]

/- Let `f : F ⟶ F'` and `h : H ⟶ H'` be morphisms of Nisnevich sheaves of abelian groups. The map
`f ⊗ h` followed by the exchange of the factors of `F' ⊗ H'` is the exchange of the factors of
`F ⊗ H` followed by `h ⊗ f`. -/
private theorem swapMap_naturality {F F' H H' : NisModules (k := k)} (f : F ⟶ F') (h : H ⟶ H') :
    (N.functor.map f).app H ≫ (N.functor.obj F').map h ≫ swapMap N F' H' =
      swapMap N F H ≫ (N.functor.map h).app F ≫ (N.functor.obj H').map f := by
  have h₁ := NatTrans.congr_app ((swapNat N).naturality f) H
  have h₂ := ((swapNat N).app F').naturality h
  have h₃ := (N.functor.map h).naturality f
  change (N.functor.map f).app H ≫ swapMap N F' H =
    swapMap N F H ≫ (N.functor.obj H).map f at h₁
  change (N.functor.obj F').map h ≫ swapMap N F' H' =
    swapMap N F' H ≫ (N.functor.map h).app F' at h₂
  rw [h₂, reassoc_of% h₁, h₃]

/-! ### Generators of the singular sheaves of the reduced tori

The classes of the finite correspondences from `Δⁿ × U` to a torus generate the term of degree `n`
of the singular simplicial Nisnevich sheaf of the reduced torus.
-/

open FiniteTransferProductModels MotivicStandardSchemes MotivicCupSquare.Internal

variable {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} (S : TransferSheafificationModel D G)
  (T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E) (C := C) (A := A) (R := R))

private theorem generates_singularClass (q : ℕ) (n : SimplexCategoryᵒᵖ) :
    Generates ((singularNis D G P E C A R S T q).obj n)
      (fun U => Set.range (singularClass (S := S) T q n U.unop)) := by
  let F := (T.singular q).object.obj n
  let 𝓖 := graphRestriction D G F.obj
  let e := S.underlyingIso.app F
  let u (U : (SmoothScheme k)ᵒᵖ) (x : 𝓖.obj U) :
      ((singularNis D G P E C A R S T q).obj n).obj.obj U :=
    (S.adjunction.unit.app F).hom.app (op ⟨U.unop⟩) x
  have hu (U : (SmoothScheme k)ᵒᵖ) (x : 𝓖.obj U) :
      e.inv.hom.app U ((nisUnit 𝓖).app U x) = u U x := by
    have h : e.hom.hom.app U (u U x) = (nisUnit 𝓖).app U x :=
      congrArg (fun g => g.app U x) (S.unit_eq F)
    refine (congrArg (fun y => e.inv.hom.app U y) h).symm.trans ?_
    exact congrArg (fun g : (singularNis D G P E C A R S T q).obj n ⟶ _ => g.hom.app U (u U x))
      e.hom_inv_id
  let a (U : (SmoothScheme k)ᵒᵖ) := ((T.singular q).degreeIso n).app (op ⟨U.unop⟩)
  let b (U : (SmoothScheme k)ᵒᵖ) := (T.reduced q).object.obj.mapIso
    (eqToIso (C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨U.unop⟩)).op
  have hclass (U : (SmoothScheme k)ᵒᵖ)
      (z : Cycles (P.obj (A.simplex.obj n.unop) U.unop) (A.torus q)) :
      singularClass (S := S) T q n U.unop z =
        u U ((a U).inv ((b U).hom (torusClass T q (P.obj (A.simplex.obj n.unop) U.unop) z))) := rfl
  have hsurj (U : (SmoothScheme k)ᵒᵖ) (x : 𝓖.obj U) :
      ∃ z, singularClass (S := S) T q n U.unop z = u U x := by
    obtain ⟨z, hz⟩ := torusClass_surjective T q (P.obj (A.simplex.obj n.unop) U.unop)
      ((b U).inv ((a U).hom x))
    refine ⟨z, ?_⟩
    rw [hclass, hz]
    exact congrArg (u U) ((congrArg (fun y => (a U).inv y) ((b U).inv_hom_id_apply _)).trans
      ((a U).hom_inv_id_apply x))
  refine (generates_nisUnit (𝓖 := 𝓖) (S := fun _ => Set.univ) (fun _ _ _ _ _ => trivial)
    (fun _ => AddSubgroup.closure_univ)).of_iso e.symm ?_ ?_
  · rintro U V f _ ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := hsurj V (𝓖.map f ((a U).inv ((b U).hom
      (torusClass T q (P.obj (A.simplex.obj n.unop) U.unop) z))))
    refine ⟨z', hz'.trans ?_⟩
    exact (S.adjunction.unit.app F).hom.naturality_apply ((graphFunctor D G).map f.unop).op _
  · rintro U _ ⟨x, -, rfl⟩
    obtain ⟨z, hz⟩ := hsurj U x
    exact ⟨z, hz.trans (hu U x).symm⟩

end MathlibExt.AlgebraicGeometry.MotivicTensorSwap

end

/-! ## The shuffle map commutes with the exchange of the two factors

Suppose that the tensor product of Nisnevich sheaves preserves zero morphisms in both variables. For
two simplicial Nisnevich sheaves of abelian groups, the shuffle map from the tensor product of their
alternating complexes to the alternating complex of their degreewise tensor product commutes with
the exchanges of the two factors, where the exchange of the factors of the tensor product of
complexes carries the Koszul sign.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicShuffleSymmetry

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicCycleProducts MotivicTensorSwap MotivicCupSquare.Internal
open scoped Simplicial

/-! ### Exchanging the two blocks of a shuffle -/

section Shuffles

/- There are finitely many `(a, b)` shuffles. -/
private instance instFintypeShuffle (a b : ℕ) : Fintype (Shuffle a b) := Fintype.ofFinite _

/- The permutation obtained from a permutation of two blocks by exchanging the two blocks. -/
private def flipPerm {a b : ℕ} (s : Equiv.Perm (Fin (a + b))) : Equiv.Perm (Fin (b + a)) :=
  finAddFlip.trans (s.trans (finCongr (Nat.add_comm a b)))

private theorem val_flipPerm_castAdd {a b : ℕ} (s : Equiv.Perm (Fin (a + b))) (j : Fin b) :
    (flipPerm s (Fin.castAdd a j) : ℕ) = s (Fin.natAdd a j) := by
  simp [flipPerm]

private theorem val_flipPerm_natAdd {a b : ℕ} (s : Equiv.Perm (Fin (a + b))) (j : Fin a) :
    (flipPerm s (Fin.natAdd b j) : ℕ) = s (Fin.castAdd b j) := by
  simp [flipPerm]

/- The shuffle obtained by exchanging the two blocks. -/
private def flipShuffle {a b : ℕ} (s : Shuffle a b) : Shuffle b a :=
  ⟨flipPerm s.1, by
    constructor
    · intro i j hij
      have h : (s.1 (Fin.natAdd a i) : ℕ) < s.1 (Fin.natAdd a j) := s.2.2 hij
      rw [Fin.lt_def, val_flipPerm_castAdd, val_flipPerm_castAdd]
      exact h
    · intro i j hij
      have h : (s.1 (Fin.castAdd b i) : ℕ) < s.1 (Fin.castAdd b j) := s.2.1 hij
      rw [Fin.lt_def, val_flipPerm_natAdd, val_flipPerm_natAdd]
      exact h⟩

private theorem val_flipShuffle_castAdd {a b : ℕ} (s : Shuffle a b) (j : Fin b) :
    ((flipShuffle s).1 (Fin.castAdd a j) : ℕ) = s.1 (Fin.natAdd a j) := val_flipPerm_castAdd s.1 j

private theorem val_flipShuffle_natAdd {a b : ℕ} (s : Shuffle a b) (j : Fin a) :
    ((flipShuffle s).1 (Fin.natAdd b j) : ℕ) = s.1 (Fin.castAdd b j) := val_flipPerm_natAdd s.1 j

private theorem flipShuffle_flipShuffle {a b : ℕ} (s : Shuffle a b) : flipShuffle (flipShuffle s) =
    s := by
  apply Subtype.ext
  ext i
  induction i using Fin.addCases with
  | left i => rw [val_flipShuffle_castAdd, val_flipShuffle_natAdd]
  | right i => rw [val_flipShuffle_natAdd, val_flipShuffle_castAdd]

/- Exchanging the two blocks is a bijection between `(a, b)` and `(b, a)` shuffles. -/
private def flipShuffleEquiv (a b : ℕ) : Shuffle a b ≃ Shuffle b a where
  toFun := flipShuffle
  invFun := flipShuffle
  left_inv _ := by exact flipShuffle_flipShuffle _
  right_inv _ := by exact flipShuffle_flipShuffle _

private theorem sign_flipShuffle {a b : ℕ} (s : Shuffle a b) :
    Equiv.Perm.sign (flipShuffle s).1 = (-1) ^ (a * b) * Equiv.Perm.sign s.1 := by
  have h : (flipShuffle s).1 =
      ((finCongr (Nat.add_comm a b)).symm.trans s.1).trans (finCongr (Nat.add_comm a b)) *
        finAddFlip.trans (finCongr (Nat.add_comm a b)) := by
    ext i
    simp [flipShuffle, flipPerm]
  rw [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_symm_trans_trans, sign_blockExchange, mul_comm]

/- The first shuffle surjection, from a simplex of dimension `n = a + b`. -/
private def firstMap {a b n : ℕ} (s : Shuffle a b) (h : a + b = n) : ⦋n⦌ ⟶ ⦋a⦌ :=
  eqToHom (by rw [h]) ≫ shuffleFirst s

/- The second shuffle surjection, from a simplex of dimension `n = a + b`. -/
private def secondMap {a b n : ℕ} (s : Shuffle a b) (h : a + b = n) : ⦋n⦌ ⟶ ⦋b⦌ :=
  eqToHom (by rw [h]) ≫ shuffleSecond s

private theorem val_firstMap {a b n : ℕ} (s : Shuffle a b) (h : a + b = n) (i : Fin (n + 1)) :
    ((firstMap s h).toOrderHom i : ℕ) =
      (Finset.univ.filter fun j : Fin a => (s.1 (Fin.castAdd b j)).val < i.val).card := by
  subst h
  rw [firstMap, eqToHom_refl, Category.id_comp]
  rfl

private theorem val_secondMap {a b n : ℕ} (s : Shuffle a b) (h : a + b = n) (i : Fin (n + 1)) :
    ((secondMap s h).toOrderHom i : ℕ) =
      (Finset.univ.filter fun j : Fin b => (s.1 (Fin.natAdd a j)).val < i.val).card := by
  subst h
  rw [secondMap, eqToHom_refl, Category.id_comp]
  rfl

private theorem firstMap_flipShuffle {a b n : ℕ} (s : Shuffle a b) (h : a + b = n) (h' : b + a = n)
    :
    firstMap (flipShuffle s) h' = secondMap s h := by
  ext i : 3
  apply Fin.ext
  rw [val_firstMap, val_secondMap]
  simp only [val_flipShuffle_castAdd]

private theorem secondMap_flipShuffle {a b n : ℕ} (s : Shuffle a b) (h : a + b = n) (h' : b + a = n)
    :
    secondMap (flipShuffle s) h' = firstMap s h := by
  ext i : 3
  apply Fin.ext
  rw [val_firstMap, val_secondMap]
  simp only [val_flipShuffle_natAdd]

end Shuffles

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k)

-- In what follows the tensor product of Nisnevich sheaves is supposed to preserve zero morphisms in
-- both variables.
variable [N.functor.PreservesZeroMorphisms] [∀ F, (N.functor.obj F).PreservesZeroMorphisms]

/- The shuffle map on the summand `F_a ⊗ H_b`, in degree `n = a + b`. -/
private theorem ι_shuffle (Z : EilenbergZilberModel N)
    (F H : SimplicialObject (NisModules (k := k)))
    (a b n : ℕ) (h : a + b = n) :
    HomologicalComplex.ιMapBifunctor (alternatingChains F) (alternatingChains H) N.functor
      (ComplexShape.down ℕ) a b n h ≫ (Z.shuffle F H).f n =
    ∑ s : Shuffle a b, ((Equiv.Perm.sign s.1 : ℤˣ) : ℤ) •
      ((N.functor.map (F.map (firstMap s h).op)).app (H.obj (op ⦋b⦌)) ≫
        (N.functor.obj (F.obj (op ⦋n⦌))).map (H.map (secondMap s h).op)) := by
  subst h
  refine (Z.shuffle_summand F H a b).trans ?_
  unfold shuffleComponent
  refine Finset.sum_congr (by ext; simp) fun s _ => ?_
  rw [firstMap, secondMap, eqToHom_refl, Category.id_comp, Category.id_comp]

/- **The shuffle map commutes with the exchange of the two factors.** For simplicial Nisnevich
sheaves of abelian groups `F` and `H`, let `C` denote the alternating complex and let `F ⊗ H` be the
degreewise tensor product. The shuffle map `C(F) ⊗ C(H) ⟶ C(F ⊗ H)` followed by the exchange of the
factors is the exchange of the factors with its Koszul sign, `C(F) ⊗ C(H) ⟶ C(H) ⊗ C(F)`, followed
by the shuffle map. -/
private theorem shuffle_simplicialSwap (Z : EilenbergZilberModel N)
    (F H : SimplicialObject (NisModules (k := k))) :
    Z.shuffle F H ≫
        (AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialSwap (swapNat N) F H) =
      totalSwap (ComplexShape.down ℕ) (swapNat N) (alternatingChains F)
        (alternatingChains H) ≫ Z.shuffle H F := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b h
  have h' : a + b = n := h
  have h'' : b + a = n := by omega
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reassoc_of% ι_shuffle N Z F H a b n h',
    reassoc_of% ι_totalSwap (ComplexShape.down ℕ) (swapNat N) (alternatingChains F)
      (alternatingChains H) a b n h h'', Linear.units_smul_comp, Category.assoc,
    ι_shuffle N Z H F b a n h'', Preadditive.comp_sum, Preadditive.sum_comp, Finset.smul_sum]
  refine Fintype.sum_equiv (flipShuffleEquiv a b) _ _ fun s => ?_
  have hs : (flipShuffleEquiv a b) s = flipShuffle s := rfl
  rw [hs, firstMap_flipShuffle s h' h'', secondMap_flipShuffle s h' h'', sign_flipShuffle,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Units.val_mul, Category.assoc]
  change _ • ((N.functor.map (F.map (firstMap s h').op)).app (H.obj (op ⦋b⦌)) ≫
    (N.functor.obj (F.obj (op ⦋n⦌))).map (H.map (secondMap s h').op) ≫
      swapMap N (F.obj (op ⦋n⦌)) (H.obj (op ⦋n⦌))) = _
  rw [swapMap_naturality, Units.smul_def, smul_smul]
  congr 1
  have hσ : ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) b a =
      (-1 : ℤˣ) ^ (b * a) := rfl
  rw [hσ, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← pow_add, mul_comm b a,
    Even.neg_one_pow ⟨a * b, rfl⟩, one_mul]

end MathlibExt.AlgebraicGeometry.MotivicShuffleSymmetry

end

/-! ## The exchange of the factors and the products of singular chains of reduced tori

Let `φ` be an endomorphism of the singular simplicial sheaf of a reduced torus with `q + q`
coordinates over a field which exchanges the two factors of the classes of the products of cycles.
Then the external product of the singular sheaves of the reduced torus with `q` coordinates,
preceded by the exchange of its two factors, is the external product followed by `φ`. If the tensor
product of Nisnevich sheaves preserves zero morphisms in both variables, the same holds for the
unshifted multiplication of the singular complexes, that is the shuffle map followed by the external
product.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicTateSymmetry

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels MotivicCycleProducts
open MotivicTensorOperations
open NisnevichSheafGenerators MotivicCupSquare.Internal
open MotivicTensorSwap MotivicShuffleSymmetry
open scoped Simplicial

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k)
  {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} {S : TransferSheafificationModel D G}
  (T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R))

/- The permutation of `q + q` letters which exchanges the two blocks of `q` letters. -/
private abbrev swapBlocks (q : ℕ) : Equiv.Perm (Fin (q + q)) := finAddFlip

/- The permutation of `q + q` letters which exchanges the two blocks of `q` letters has sign
`(-1) ^ (q * q)`. -/
private theorem sign_swapBlocks (q : ℕ) : Equiv.Perm.sign (swapBlocks q) = (-1) ^ (q * q) := by
  rw [← sign_blockExchange q q]
  congr 1

/- An endomorphism of the singular simplicial sheaf of the reduced torus with `q + q` coordinates
which exchanges the two factors of the classes of the products of cycles. -/
private def IsExchange (J : TorusConcatenation A) {q : ℕ}
    (φ : singularNis D G P E C A R S T (q + q) ⟶ singularNis D G P E C A R S T (q + q)) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (U : SmoothScheme k)
    (z w : Cycles (P.obj (A.simplex.obj n.unop) U) (A.torus q)),
    (φ.app n).hom.app (op U) (singularClass (S := S) T (q + q) n U
        (diagonalCycleProduct (D := D) (G := G) (E := E) J q q _ z w)) =
      singularClass (S := S) T (q + q) n U
        (diagonalCycleProduct (D := D) (G := G) (E := E) J q q _ w z)

variable {T}

/- Exchanging the two factors of the external product of the singular sheaves exchanges the two
factors of the products of cycles. -/
private theorem simplicialSwap_pairing {J : TorusConcatenation A}
    (M : SingularCycleProduct (S := S) N T J) {q : ℕ}
    {φ : singularNis D G P E C A R S T (q + q) ⟶ singularNis D G P E C A R S T (q + q)}
    (hφ : IsExchange T J φ) :
    simplicialSwap (swapNat N) (singularNis D G P E C A R S T q)
      (singularNis D G P E C A R S T q) ≫ M.pairing q q = M.pairing q q ≫ φ := by
  apply NatTrans.ext
  funext n
  refine (generates_tensor N (generates_singularClass S T q n)
    (generates_singularClass S T q n)).hom_ext ?_
  rintro U _ ⟨_, ⟨z, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  change ((M.pairing q q).app n).hom.app U ((swapMap N _ _).hom.app U (tensorElement N _ _ U _ _)) =
    (φ.app n).hom.app U
      (((M.pairing q q).app n).hom.app U (tensorElement N _ _ U _ _))
  rw [swapMap_tensorElement]
  refine (M.cycle_pairing q q n U.unop w z).trans ?_
  refine (hφ n U.unop z w).symm.trans ?_
  exact congrArg _ (M.cycle_pairing q q n U.unop z w).symm

/- Suppose that the tensor product of Nisnevich sheaves preserves zero morphisms in both variables,
and let `C(q)` be the alternating complex of the singular simplicial Nisnevich sheaf of the reduced
torus with `q` coordinates. The multiplication `C(q) ⊗ C(q) ⟶ C(2q)`, that is the shuffle map
followed by the external product of cycles, preceded by the exchange of the factors with its Koszul
sign, is the multiplication followed by an endomorphism of `C(2q)` which exchanges the two factors
of the products of cycles. -/
private theorem totalSwap_unshiftedMultiplication [N.functor.PreservesZeroMorphisms]
    [∀ F, (N.functor.obj F).PreservesZeroMorphisms] {J : TorusConcatenation A}
    (M : SingularCycleProduct (S := S) N T J) (Z : EilenbergZilberModel N) {q : ℕ}
    {φ : singularNis D G P E C A R S T (q + q) ⟶ singularNis D G P E C A R S T (q + q)}
    (hφ : IsExchange T J φ) :
    totalSwap (ComplexShape.down ℕ) (swapNat N)
        (torusChains (S := S) T q) (torusChains (S := S) T q) ≫
          unshiftedMultiplication (S := S) N T M Z q q =
      unshiftedMultiplication (S := S) N T M Z q q ≫
        (AlgebraicTopology.alternatingFaceMapComplex _).map φ := by
  unfold unshiftedMultiplication
  rw [← reassoc_of% shuffle_simplicialSwap N Z (singularNis D G P E C A R S T q)
    (singularNis D G P E C A R S T q), ← Functor.map_comp, simplicialSwap_pairing N M hφ,
    Functor.map_comp, Category.assoc]

end MathlibExt.AlgebraicGeometry.MotivicTateSymmetry

end

/-! ## The exchange of the factors and shifted products

Suppose that the tensor product of Nisnevich sheaves is additive in both variables. A product
`E ⊗ E ⟶ Y` of cochain complexes of Nisnevich sheaves gives a product `E⟦a⟧ ⊗ E⟦a⟧ ⟶ Y⟦a + a⟧`. When
the first one is compatible with the exchange of the factors, up to an endomorphism of `Y`, so is
the second one, up to the sign `(-1) ^ (a * a)`.
-/

section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicTensorShift

open _root_.CategoryTheory
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicCycleProducts MotivicTensorOperations MotivicTensorSwap MotivicCupSquare.Internal

-- In what follows the tensor product of Nisnevich sheaves is supposed additive in both variables.
variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive] [∀ F, (N.functor.obj F).Additive]

/- Let `ρ` be an endomorphism of `Y` such that the exchange of the factors of `E ⊗ E`, followed by
`e₁ : E ⊗ E ⟶ Y₁` and `e₂ : Y₁ ⟶ Y`, is `e₁` followed by `e₂` and `ρ`. Then the exchange of the
factors of `E⟦a⟧ ⊗ E⟦a⟧`, followed by the map `m` to `Y⟦a + a⟧` given by `e₁` and `e₂`, is
`(-1) ^ (a * a)` times `m` followed by the shift of `ρ`. The complexes `E⟦a⟧` and `Y⟦a + a⟧` and the
maps are given up to equality. -/
private theorem totalSwap_comp_shifted {E Y₁ Y K L : CochainComplex (NisModules (k := k)) ℤ}
    {a c : ℤ}
    (hc : a + a = c) (e₁ : cochainTensor N E E ⟶ Y₁) (e₂ : Y₁ ⟶ Y) (ρ : Y ⟶ Y)
    (h : totalSwap (ComplexShape.up ℤ) (swapNat N) E E ≫ e₁ ≫ e₂ = e₁ ≫ e₂ ≫ ρ)
    (hK : K = E⟦a⟧) (hL : L = Y⟦c⟧) {m : cochainTensor N K K ⟶ L}
    (hm : HEq m ((tensorShiftIso N E E a a).hom ≫
      eqToHom (congrArg (fun x : ℤ => (cochainTensor N E E)⟦x⟧) hc) ≫ e₁⟦c⟧' ≫ e₂⟦c⟧'))
    {r : L ⟶ L} (hr : HEq r (ρ⟦c⟧')) :
    totalSwap (ComplexShape.up ℤ) (swapNat N) K K ≫ m =
      (a * a).negOnePow • (m ≫ r) := by
  subst hK hL hc
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hr
  have h' : (totalSwap (ComplexShape.up ℤ) (swapNat N) E E)⟦a + a⟧' ≫
      e₁⟦a + a⟧' ≫ e₂⟦a + a⟧' = e₁⟦a + a⟧' ≫ e₂⟦a + a⟧' ≫ ρ⟦a + a⟧' := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h]
  rw [eqToHom_refl, Category.id_comp, ← Category.assoc, totalSwap_tensorShiftIso,
    Linear.units_smul_comp, Category.assoc, h', Category.assoc, Category.assoc]

end MathlibExt.AlgebraicGeometry.MotivicTensorShift

end

/-! ## The exchange of the factors in the multiplication of the Tate complexes

Suppose that the tensor product of Nisnevich sheaves is additive in both variables, and let `ℤ(q)`
be the Tate complex of weight `q ≥ 0` of Nisnevich sheaves over a field. The product
`ℤ(q) ⊗ ℤ(q) ⟶ ℤ(2q)`, preceded by the exchange of the two factors with its Koszul sign, is
`(-1) ^ (q * q)` times the product followed by an endomorphism of `ℤ(2q)`, given by an endomorphism
of the singular sheaf which exchanges the two factors of the products of cycles.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicTateCommutativity

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels MotivicCycleProducts
open MotivicTensorOperations MotivicTensorSwap MotivicTateSymmetry MotivicTensorShift
open MotivicCupSquare.Internal

section Natural

-- In what follows the tensor product of Nisnevich sheaves is supposed additive in both variables.
variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive] [∀ F, (N.functor.obj F).Additive]
  {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} (S : TransferSheafificationModel D G)
  (T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R))

/- The Tate complex of weight `q`, for a natural number `q`. -/
private abbrev naturalTate (q : ℕ) : CochainComplex (NisModules (k := k)) ℤ :=
  naturalTateComplex (D := D) (G := G) (P := P) (E := E) (C := C) (A := A) (R := R) (S := S) T q

variable {S T}

/- The endomorphism of the Tate complex of weight `q ≥ 0` given by an endomorphism of the singular
simplicial sheaf of the reduced torus with `q` coordinates. -/
private def naturalEnd {q : ℕ}
    (φ : singularNis D G P E C A R S T q ⟶ singularNis D G P E C A R S T q) :
    naturalTate S T q ⟶ naturalTate S T q :=
  ((negativeEmbedding.extendFunctor (NisModules (k := k))).map
    ((AlgebraicTopology.alternatingFaceMapComplex _).map φ))⟦-(q : ℤ)⟧'

private theorem nonempty_homotopy_naturalEnd {q : ℕ}
    {φ : singularNis D G P E C A R S T q ⟶ singularNis D G P E C A R S T q} {m : ℤ}
    (h : Nonempty (Homotopy
      ((AlgebraicTopology.alternatingFaceMapComplex (NisModules (k := k))).map φ) (m • 𝟙 _))) :
    Nonempty (Homotopy (naturalEnd φ) (m • 𝟙 _)) := by
  obtain ⟨h⟩ := h
  refine ⟨((h.extend negativeEmbedding).shift (-(q : ℤ))).trans (Homotopy.ofEq ?_)⟩
  change ((negativeEmbedding.extendFunctor (NisModules (k := k))).map
    (m • 𝟙 _))⟦-(q : ℤ)⟧' = _
  rw [Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zsmul,
    CategoryTheory.Functor.map_id]
  rfl

private theorem totalSwap_extended {J : TorusConcatenation A}
    (M : SingularCycleProduct (S := S) N T J) (Z : EilenbergZilberModel N)
    (V : NegativeTensorComparison N) {q : ℕ}
    {φ : singularNis D G P E C A R S T (q + q) ⟶ singularNis D G P E C A R S T (q + q)}
    (hφ : IsExchange T J φ) :
    totalSwap (ComplexShape.up ℤ) (swapNat N)
        ((torusChains (S := S) T q).extend negativeEmbedding)
        ((torusChains (S := S) T q).extend negativeEmbedding) ≫
      (V.iso (torusChains (S := S) T q) (torusChains (S := S) T q)).hom ≫
        (negativeEmbedding.extendFunctor (NisModules (k := k))).map
          (unshiftedMultiplication (S := S) N T M Z q q) =
    (V.iso (torusChains (S := S) T q) (torusChains (S := S) T q)).hom ≫
      (negativeEmbedding.extendFunctor (NisModules (k := k))).map
        (unshiftedMultiplication (S := S) N T M Z q q) ≫
      (negativeEmbedding.extendFunctor (NisModules (k := k))).map
        ((AlgebraicTopology.alternatingFaceMapComplex _).map φ) := by
  rw [← Category.assoc, totalSwap_negativeTensor, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, totalSwap_unshiftedMultiplication N M Z hφ]

/- The multiplication of the Tate complexes, written with the chains of the reduced torus. -/
private theorem naturalMultiplication_heq {J : TorusConcatenation A}
    (M : SingularCycleProduct (S := S) N T J) (Z : EilenbergZilberModel N)
    (V : NegativeTensorComparison N) (q : ℕ) (hc : -(q : ℤ) + -(q : ℤ) = -((q + q : ℕ) : ℤ)) :
    HEq (naturalMultiplication (S := S) N T M Z V q q)
      ((tensorShiftIso N ((torusChains (S := S) T q).extend negativeEmbedding)
          ((torusChains (S := S) T q).extend negativeEmbedding) (-(q : ℤ)) (-(q : ℤ))).hom ≫
        eqToHom (congrArg (fun a : ℤ =>
          (cochainTensor N ((torusChains (S := S) T q).extend negativeEmbedding)
            ((torusChains (S := S) T q).extend negativeEmbedding))⟦a⟧) hc) ≫
        ((V.iso (torusChains (S := S) T q)
          (torusChains (S := S) T q)).hom)⟦-((q + q : ℕ) : ℤ)⟧' ≫
        ((negativeEmbedding.extendFunctor (NisModules (k := k))).map
          (unshiftedMultiplication (S := S) N T M Z q q))⟦-((q + q : ℕ) : ℤ)⟧') := HEq.rfl

/- **The exchange of the two factors in the multiplication of the Tate complexes.** Let `ℤ(q)` be
the Tate complex of weight `q ≥ 0` of Nisnevich sheaves over a field. The multiplication
`ℤ(q) ⊗ ℤ(q) ⟶ ℤ(2q)`, preceded by the exchange of the two factors with its Koszul sign, is
`(-1) ^ (q * q)` times the multiplication followed by an endomorphism of `ℤ(2q)` which exchanges the
two factors of the products of cycles. -/
private theorem totalSwap_naturalMultiplication {J : TorusConcatenation A}
    (M : SingularCycleProduct (S := S) N T J) (Z : EilenbergZilberModel N)
    (V : NegativeTensorComparison N) {q : ℕ}
    {φ : singularNis D G P E C A R S T (q + q) ⟶ singularNis D G P E C A R S T (q + q)}
    (hφ : IsExchange T J φ) :
    totalSwap (ComplexShape.up ℤ) (swapNat N) (naturalTate S T q)
        (naturalTate S T q) ≫ naturalMultiplication (S := S) N T M Z V q q =
      (-(q : ℤ) * -(q : ℤ)).negOnePow • (naturalMultiplication (S := S) N T M Z V q q ≫
        naturalEnd φ) :=
  have hc : -(q : ℤ) + -(q : ℤ) = -((q + q : ℕ) : ℤ) := by omega
  totalSwap_comp_shifted N hc _ _ _ (totalSwap_extended N M Z V hφ) rfl rfl
    (naturalMultiplication_heq N M Z V q hc) HEq.rfl

end Natural

end MathlibExt.AlgebraicGeometry.MotivicTateCommutativity

end

/-! ## The multiplication of the coefficient complexes is commutative up to homotopy

Suppose that the tensor product of Nisnevich sheaves is additive in both variables, and let `A(q)`
be the motivic complex of integer weight `q` with coefficients in an abelian group `A`, over a
field. For a symmetric bilinear map `A ⊗ A ⟶ A'`, the product `A(q) ⊗ A(q) ⟶ A'(2q)`, preceded by
the exchange of the two factors with its Koszul sign, is chain homotopic to the product itself. In
negative weights the Tate complex is zero, and so is the product.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCoefficientCommutativity

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels MotivicCycleProducts
open MotivicTensorOperations NisnevichSheafGenerators
open MotivicTensorSwap MotivicTateSymmetry MotivicTateCommutativity MotivicCupSquare.Internal

-- In what follows the tensor product of Nisnevich sheaves is supposed additive in both variables.
variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive] [∀ F, (N.functor.obj F).Additive]

section SwapStable

/- A product `m : K ⊗ K ⟶ L` is stable under the exchange of the factors when, for some sign `ε`
and some endomorphism `ρ` of `L` homotopic to `ε`, the product preceded by the signed exchange of
the factors is `ε • (m ≫ ρ)`. -/
private def IsSwapStable {K L : CochainComplex (NisModules (k := k)) ℤ}
    (m : cochainTensor N K K ⟶ L) :
    Prop :=
  ∃ (ε : ℤˣ) (ρ : L ⟶ L), Nonempty (Homotopy ρ ((ε : ℤ) • 𝟙 L)) ∧
    totalSwap (ComplexShape.up ℤ) (swapNat N) K K ≫ m = (ε : ℤ) • (m ≫ ρ)

/- The value of a product preceded by the signed exchange of the factors. -/
private theorem totalSwap_tensorElement {K L : CochainComplex (NisModules (k := k)) ℤ}
    (m : cochainTensor N K K ⟶ L) (i j n : ℤ) (h : i + j = n) (h' : j + i = n)
    (U : (SmoothScheme k)ᵒᵖ) (x : (K.X i).obj.obj U) (y : (K.X j).obj.obj U) :
    ((totalSwap (ComplexShape.up ℤ) (swapNat N) K K ≫ m).f n).hom.app U
        ((HomologicalComplex.ιMapBifunctor K K N.functor (ComplexShape.up ℤ) i j n h).hom.app U
          (tensorElement N _ _ U x y)) =
      ((ComplexShape.σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) j i : ℤˣ) : ℤ) •
        (m.f n).hom.app U
          ((HomologicalComplex.ιMapBifunctor K K N.functor (ComplexShape.up ℤ) j i n h').hom.app U
            (tensorElement N _ _ U y x)) := by
  have h₁ : HomologicalComplex.ιMapBifunctor K K N.functor (ComplexShape.up ℤ) i j n h ≫
      (totalSwap (ComplexShape.up ℤ) (swapNat N) K K).f n =
      ((ComplexShape.σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) j i : ℤˣ) : ℤ) •
        (swapMap N (K.X i) (K.X j) ≫
          HomologicalComplex.ιMapBifunctor K K N.functor (ComplexShape.up ℤ) j i n h') :=
    ι_totalSwap (ComplexShape.up ℤ) (swapNat N) K K i j n h h'
  have h₂ := congrArg (fun g => (m.f n).hom.app U (g.hom.app U (tensorElement N _ _ U x y))) h₁
  refine h₂.trans ?_
  change (m.f n).hom.app U ((_ : ℤ) • (HomologicalComplex.ιMapBifunctor K K N.functor
    (ComplexShape.up ℤ) j i n h').hom.app U ((swapMap N _ _).hom.app U _)) = _
  rw [map_zsmul, swapMap_tensorElement]

private theorem isSwapStable_zero (K L : CochainComplex (NisModules (k := k)) ℤ) :
    IsSwapStable N (0 : cochainTensor N K K ⟶ L) :=
  ⟨1, 𝟙 L, ⟨Homotopy.ofEq (by simp)⟩, by simp⟩

private theorem IsSwapStable.of_heq {K K' L L' : CochainComplex (NisModules (k := k)) ℤ}
    (hK : K = K') (hL : L = L') {m : cochainTensor N K K ⟶ L} {m' : cochainTensor N K' K' ⟶ L'}
    (h : HEq m m') (hm' : IsSwapStable N m') : IsSwapStable N m := by
  subst hK hL
  cases h
  exact hm'

variable {N} in
private theorem IsSwapStable.nonempty_homotopy {K L : CochainComplex (NisModules (k := k)) ℤ}
    {m : cochainTensor N K K ⟶ L} (hm : IsSwapStable N m) :
    Nonempty (Homotopy (totalSwap (ComplexShape.up ℤ) (swapNat N) K K ≫ m)
      m) := by
  obtain ⟨ε, ρ, ⟨h⟩, hm⟩ := hm
  refine ⟨(Homotopy.ofEq ?_).trans (((h.compLeft m).compLeft ((ε : ℤ) • 𝟙 _)).trans
    (Homotopy.ofEq ?_))⟩
  · rw [hm, Preadditive.zsmul_comp, Category.id_comp]
  · rw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, Category.comp_id,
      smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

end SwapStable

variable {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} {S : TransferSheafificationModel D G}
  (T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R))

section IntegerWeights

private theorem isSwapStable_naturalMultiplication {J : TorusConcatenation A}
    (M : SingularCycleProduct (S := S) N T J) (Z : EilenbergZilberModel N)
    (V : NegativeTensorComparison N) (q : ℕ) :
    IsSwapStable N (naturalMultiplication (S := S) N T M Z V q q) := by
  have hε : (-(q : ℤ) * -(q : ℤ)).negOnePow = Equiv.Perm.sign (swapBlocks q) := by
    rw [sign_swapBlocks, neg_mul_neg, ← Nat.cast_mul, Int.negOnePow_def, zpow_natCast]
  obtain ⟨φ, hφ, h⟩ := exists_exchange_homotopic_sign T S J q
  refine ⟨(-(q : ℤ) * -(q : ℤ)).negOnePow, naturalEnd φ, ?_, ?_⟩
  · rw [hε]
    exact nonempty_homotopy_naturalEnd h
  · exact totalSwap_naturalMultiplication N M Z V hφ

/- The Tate complex of an integer weight `q`. -/
private abbrev tate (S : TransferSheafificationModel D G) (T : CycleComplexSystem (D := D) (G := G)
    (P := P) (E := E) (C := C) (A := A) (R := R)) (q : ℤ) :
    CochainComplex (NisModules (k := k)) ℤ :=
  tateComplex (D := D) (G := G) (P := P) (E := E) (C := C) (A := A) (R := R) (S := S) T q

private theorem tate_eq {q : ℤ} (hq : 0 ≤ q) : tate S T q = naturalTate S T q.toNat := ite_eq_left
    hq

private theorem tateMultiplication_heq {J : TorusConcatenation A}
    (M : SingularCycleProduct (S := S) N T J) (Z : EilenbergZilberModel N)
    (V : NegativeTensorComparison N) {q r : ℤ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    HEq (tateMultiplication (S := S) N T M Z V q r)
      (naturalMultiplication (S := S) N T M Z V q.toNat r.toNat) := by
  unfold tateMultiplication
  rw [dite_eq_left hq, dite_eq_left hr]
  exact cast_heq _ _

private theorem tateMultiplication_eq_zero {J : TorusConcatenation A}
    (M : SingularCycleProduct (S := S) N T J) (Z : EilenbergZilberModel N)
    (V : NegativeTensorComparison N) {q r : ℤ} (hq : ¬ 0 ≤ q) :
    tateMultiplication (S := S) N T M Z V q r = 0 := by
  unfold tateMultiplication
  rw [dite_eq_right hq]

/- The multiplication `ℤ(q) ⊗ ℤ(q) ⟶ ℤ(2q)` of the Tate complex of an integer weight `q` is stable
under the exchange of the factors. -/
private theorem isSwapStable_tateMultiplication {J : TorusConcatenation A}
    (M : SingularCycleProduct (S := S) N T J) (Z : EilenbergZilberModel N)
    (V : NegativeTensorComparison N) (q : ℤ) :
    IsSwapStable N (tateMultiplication (S := S) N T M Z V q q) := by
  by_cases hq : 0 ≤ q
  · refine IsSwapStable.of_heq N (tate_eq T hq) ?_ (tateMultiplication_heq N T M Z V hq hq)
      (isSwapStable_naturalMultiplication N T M Z V q.toNat)
    rw [← Int.toNat_add hq hq]
    exact tate_eq T (add_nonneg hq hq)
  · rw [tateMultiplication_eq_zero N T M Z V hq]
    exact isSwapStable_zero N _ _

end IntegerWeights

section Coefficients

variable (B : CoefficientComplexSystem (D := D) (G := G) (P := P) (E := E)
  (C := C) (A := A) (R := R) (S := S) T N)

omit [N.functor.Additive] [∀ F, (N.functor.obj F).Additive] in
/- The coefficients generate the constant sheaf. -/
private theorem generates_constantElement (V : ModuleCat.{1} ℤ) :
    Generates (constantCoefficient (k := k) V) (fun U => Set.range (constantElement V U)) := by
  have h := generates_nisUnit (k := k) (𝓖 := (Functor.const (SmoothScheme k)ᵒᵖ).obj V)
    (S := fun _ => Set.univ) (fun _ _ _ _ _ => trivial)
    (fun _ => (AddSubgroup.eq_top_iff' _).2 fun x => AddSubgroup.subset_closure trivial)
  simp only [Set.image_univ] at h
  exact h

omit [N.functor.Additive] [∀ F, (N.functor.obj F).Additive] in
private theorem coefficientElement_restrict (V : ModuleCat.{1} ℤ) (q n : ℤ)
    {U U' : (SmoothScheme k)ᵒᵖ}
    (a : U ⟶ U') (x : ((tate S T q).X n).obj.obj U) (v : V) :
    (((B.weightFunctor q).obj V).X n).obj.map a (coefficientElement N T B V q n U x v) =
      coefficientElement N T B V q n U' (((tate S T q).X n).obj.map a x) v := by
  refine ((B.termIso V q n).inv.hom.naturality_apply a _).symm.trans ?_
  refine congrArg ((B.termIso V q n).inv.hom.app U') ?_
  rw [tensorElement_restrict]
  refine congrArg (tensorElement N _ _ U' _) ?_
  exact ((nisUnit ((Functor.const (SmoothScheme k)ᵒᵖ).obj V)).naturality_apply a v).symm

omit [N.functor.Additive] [∀ F, (N.functor.obj F).Additive] in
/- Let `V` be an abelian group. As a Nisnevich sheaf, the term of degree `n` of the motivic complex
of weight `q` with coefficients in `V` is generated by the tensors of a section of the term of
degree `n` of the Tate complex of weight `q` and of an element of `V`. -/
private theorem generates_coefficientElement (V : ModuleCat.{1} ℤ) (q n : ℤ) :
    Generates (((B.weightFunctor q).obj V).X n)
      (fun U => {t | ∃ x v, coefficientElement N T B V q n U x v = t}) := by
  refine (generates_tensor N (generates_univ ((tate S T q).X n))
    (generates_constantElement V)).of_iso (B.termIso V q n).symm ?_ ?_
  · rintro U U' a _ ⟨x, v, rfl⟩
    exact ⟨_, v, (coefficientElement_restrict N T B V q n a x v).symm⟩
  · rintro U _ ⟨x, -, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨x, v, rfl⟩

omit [N.functor.Additive] [∀ F, (N.functor.obj F).Additive] in
/- Two morphisms from the tensor product of two terms of coefficient complexes are equal when
they agree on the tensors of coefficient elements. -/
private theorem coefficient_hom_ext {V V' : ModuleCat.{1} ℤ} {q r i j : ℤ} {K : NisModules (k := k)}
    {f g : (N.functor.obj (((B.weightFunctor q).obj V).X i)).obj
      (((B.weightFunctor r).obj V').X j) ⟶ K}
    (h : ∀ (U : (SmoothScheme k)ᵒᵖ) (x : ((tate S T q).X i).obj.obj U)
      (y : ((tate S T r).X j).obj.obj U) (v : V) (v' : V'),
      f.hom.app U (tensorElement N _ _ U (coefficientElement N T B V q i U x v)
        (coefficientElement N T B V' r j U y v')) =
      g.hom.app U (tensorElement N _ _ U (coefficientElement N T B V q i U x v)
        (coefficientElement N T B V' r j U y v'))) : f = g := by
  refine (generates_tensor N (generates_coefficientElement N T B V q i)
    (generates_coefficientElement N T B V' r j)).hom_ext ?_
  rintro U _ ⟨_, ⟨x, v, rfl⟩, _, ⟨y, v', rfl⟩, rfl⟩
  exact h U x y v v'

omit [∀ F, (N.functor.obj F).Additive] in
/- If the tensor product of Nisnevich sheaves of abelian groups is additive in its first variable,
then the functor `F ↦ F ⊗ H` is additive for every sheaf `H`. -/
private instance flip_obj_additive (H : NisModules (k := k)) : (N.functor.flip.obj H).Additive where
  map_add {K L f g} := by
    change (N.functor.map (f + g)).app H = _
    rw [Functor.map_add]
    rfl

/- The motivic complex of weight `q` with coefficients in `V` is isomorphic to the complex obtained
by tensoring the terms of the Tate complex of weight `q` with the constant sheaf of `V`. -/
private def coefficientIso (V : ModuleCat.{1} ℤ) (q : ℤ) : (B.weightFunctor q).obj V ≅
    ((N.functor.flip.obj (constantCoefficient V)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (tate S T q) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => B.termIso V q n) (by
    rintro i j hij
    obtain rfl : i + 1 = j := hij
    exact (B.differential_eq V q i).symm)

/- The endomorphism of the motivic complex of weight `q` with coefficients in `V` induced by an
endomorphism of the Tate complex of weight `q`. -/
private def coefficientEnd (V : ModuleCat.{1} ℤ) (q : ℤ) (ρ : tate S T q ⟶ tate S T q) :
    (B.weightFunctor q).obj V ⟶ (B.weightFunctor q).obj V :=
  (coefficientIso N T B V q).hom ≫
    ((N.functor.flip.obj (constantCoefficient V)).mapHomologicalComplex _).map ρ ≫
      (coefficientIso N T B V q).inv

omit [∀ F, (N.functor.obj F).Additive] in
private theorem coefficientEnd_coefficientElement (V : ModuleCat.{1} ℤ) (q : ℤ)
    (ρ : tate S T q ⟶ tate S T q) (n : ℤ) (U : (SmoothScheme k)ᵒᵖ)
    (x : ((tate S T q).X n).obj.obj U) (v : V) :
    ((coefficientEnd N T B V q ρ).f n).hom.app U (coefficientElement N T B V q n U x v) =
      coefficientElement N T B V q n U ((ρ.f n).hom.app U x) v := by
  change (B.termIso V q n).inv.hom.app U (((N.functor.map (ρ.f n)).app _).hom.app U
    ((B.termIso V q n).hom.hom.app U ((B.termIso V q n).inv.hom.app U
      (tensorElement N _ _ U x (constantElement V U v))))) = _
  have h : (B.termIso V q n).hom.hom.app U ((B.termIso V q n).inv.hom.app U
      (tensorElement N _ _ U x (constantElement V U v))) =
        tensorElement N _ _ U x (constantElement V U v) :=
    congrArg (fun g : (N.functor.obj ((tate S T q).X n)).obj (constantCoefficient V) ⟶ _ =>
      g.hom.app U (tensorElement N _ _ U x (constantElement V U v))) (B.termIso V q n).inv_hom_id
  rw [h, functor_map_app_tensorElement]
  rfl

omit [∀ F, (N.functor.obj F).Additive] in
/- An endomorphism of the Tate complex homotopic to an integer induces an endomorphism of the
coefficient complex homotopic to the same integer. -/
private theorem nonempty_homotopy_coefficientEnd (V : ModuleCat.{1} ℤ) (q : ℤ)
    {ρ : tate S T q ⟶ tate S T q} {a : ℤ} (h : Homotopy ρ (a • 𝟙 _)) :
    Nonempty (Homotopy (coefficientEnd N T B V q ρ) (a • 𝟙 _)) := by
  refine ⟨((((N.functor.flip.obj (constantCoefficient V)).mapHomotopy h).compRight
    (coefficientIso N T B V q).inv).compLeft (coefficientIso N T B V q).hom).trans
      (Homotopy.ofEq ?_)⟩
  rw [Functor.map_zsmul, CategoryTheory.Functor.map_id, Preadditive.zsmul_comp,
    Category.id_comp, Preadditive.comp_zsmul, Iso.hom_inv_id]

omit [N.functor.Additive] [∀ F, (N.functor.obj F).Additive] in
private theorem coefficientElement_zsmul (V : ModuleCat.{1} ℤ) (q n : ℤ) (U : (SmoothScheme k)ᵒᵖ)
    (a : ℤ) (x : ((tate S T q).X n).obj.obj U) (v : V) :
    coefficientElement N T B V q n U (a • x) v = a • coefficientElement N T B V q n U x v := by
  unfold coefficientElement
  rw [← tensorHom_apply, ← tensorHom_apply, map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul]

private theorem coefficientMultiplication_pure_tensor {J : TorusConcatenation A}
    {M : SingularCycleProduct (S := S) N T J} {Z : EilenbergZilberModel N}
    {V : NegativeTensorComparison N} (L : CoefficientMultiplicationSystem N T B M Z V)
    (A₁ A₂ A₃ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₂ →ₗ[ℤ] A₃) (q r i j n : ℤ)
    (h : i + j = n) (U : (SmoothScheme k)ᵒᵖ) (x : ((tate S T q).X i).obj.obj U)
    (y : ((tate S T r).X j).obj.obj U) (a : A₁) (b : A₂) :
    ((L.map A₁ A₂ A₃ μ q r).f n).hom.app U
        ((HomologicalComplex.ιMapBifunctor ((B.weightFunctor q).obj A₁)
          ((B.weightFunctor r).obj A₂) N.functor (ComplexShape.up ℤ) i j n h).hom.app U
          (tensorElement N _ _ U (coefficientElement N T B A₁ q i U x a)
            (coefficientElement N T B A₂ r j U y b))) =
      coefficientElement N T B A₃ (q + r) n U
        (((tateMultiplication N T M Z V q r).f n).hom.app U
          ((HomologicalComplex.ιMapBifunctor (tate S T q) (tate S T r) N.functor
            (ComplexShape.up ℤ) i j n h).hom.app U (tensorElement N _ _ U x y)))
        (μ (TensorProduct.tmul ℤ a b)) := by
  subst h
  exact L.pure_tensor A₁ A₂ A₃ μ q r i j U x y a b

/- For a symmetric bilinear map `A₁ ⊗ A₁ ⟶ A₂`, the multiplication `A₁(q) ⊗ A₁(q) ⟶ A₂(2q)` of the
coefficient complexes is stable under the exchange of the factors. -/
private theorem isSwapStable_coefficientMultiplication {J : TorusConcatenation A}
    {M : SingularCycleProduct (S := S) N T J} {Z : EilenbergZilberModel N}
    {V : NegativeTensorComparison N} (L : CoefficientMultiplicationSystem N T B M Z V)
    (A₁ A₂ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₁ →ₗ[ℤ] A₂)
    (hμ : ∀ a b : A₁, μ (TensorProduct.tmul ℤ a b) = μ (TensorProduct.tmul ℤ b a)) (q : ℤ) :
    IsSwapStable N (L.map A₁ A₁ A₂ μ q q) := by
  obtain ⟨ε, ρ, ⟨h⟩, hρ⟩ := isSwapStable_tateMultiplication (S := S) N T M Z V q
  refine ⟨ε, coefficientEnd N T B A₂ (q + q) ρ, nonempty_homotopy_coefficientEnd N T B A₂ _ h, ?_⟩
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  have hji : j + i = n := (add_comm j i).trans hij
  refine coefficient_hom_ext N T B fun U x y v w => ?_
  have h₁ := totalSwap_tensorElement N (tateMultiplication (S := S) N T M Z V q q) i j n hij hji
    U x y
  rw [hρ] at h₁
  refine (totalSwap_tensorElement N (L.map A₁ A₁ A₂ μ q q) i j n hij hji U _ _).trans ?_
  rw [coefficientMultiplication_pure_tensor N T B L A₁ A₁ A₂ μ q q j i n hji U y x w v,
    ← coefficientElement_zsmul, ← h₁, hμ w v]
  have h₂ : (ε : ℤ) • ((coefficientEnd N T B A₂ (q + q) ρ).f n).hom.app U
      (((L.map A₁ A₁ A₂ μ q q).f n).hom.app U
        ((HomologicalComplex.ιMapBifunctor ((B.weightFunctor q).obj A₁)
          ((B.weightFunctor q).obj A₁) N.functor (ComplexShape.up ℤ) i j n hij).hom.app U
          (tensorElement N _ _ U (coefficientElement N T B A₁ q i U x v)
            (coefficientElement N T B A₁ q j U y w)))) =
      coefficientElement N T B A₂ (q + q) n U ((ε : ℤ) • (ρ.f n).hom.app U
        (((tateMultiplication N T M Z V q q).f n).hom.app U
          ((HomologicalComplex.ιMapBifunctor (tate S T q) (tate S T q) N.functor
            (ComplexShape.up ℤ) i j n hij).hom.app U (tensorElement N _ _ U x y))))
        (μ (TensorProduct.tmul ℤ v w)) := by
    rw [coefficientMultiplication_pure_tensor N T B L A₁ A₁ A₂ μ q q i j n hij U x y v w,
      coefficientEnd_coefficientElement, ← coefficientElement_zsmul]
  exact h₂.symm

/- **The multiplication of the coefficient complexes is commutative up to homotopy.** Let `A` and
`A'` be abelian groups, and let `A(q)` be the motivic complex of integer weight `q` over a field
with coefficients in `A`. For a symmetric bilinear map `A ⊗ A ⟶ A'`, the multiplication
`A(q) ⊗ A(q) ⟶ A'(2q)`, preceded by the exchange of the two factors with its Koszul sign, is chain
homotopic to the multiplication itself. -/
private theorem nonempty_homotopy_coefficientMultiplication {J : TorusConcatenation A}
    {M : SingularCycleProduct (S := S) N T J} {Z : EilenbergZilberModel N}
    {V : NegativeTensorComparison N} (L : CoefficientMultiplicationSystem N T B M Z V)
    (A₁ A₂ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₁ →ₗ[ℤ] A₂)
    (hμ : ∀ a b : A₁, μ (TensorProduct.tmul ℤ a b) = μ (TensorProduct.tmul ℤ b a)) (q : ℤ) :
    Nonempty (Homotopy (totalSwap (ComplexShape.up ℤ) (swapNat N) _ _ ≫
      L.map A₁ A₁ A₂ μ q q) (L.map A₁ A₁ A₂ μ q q)) :=
  (isSwapStable_coefficientMultiplication N T B L A₁ A₂ μ hμ q).nonempty_homotopy

end Coefficients

end MathlibExt.AlgebraicGeometry.MotivicCoefficientCommutativity

end

/-! ## The results used in other modules -/

section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels MotivicCycleProducts
open MotivicTensorOperations NisnevichSheafGenerators MotivicTensorSwap
open MotivicCoefficientCommutativity

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} {S : TransferSheafificationModel D G}
  {T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E) (C := C) (A := A) (R := R)}
  (B : CoefficientComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)

-- An integer which annihilates `A₁` annihilates the motivic complexes with coefficients `A₁`.
public theorem zsmul_id_weightFunctor (q : ℤ) (A₁ : ModuleCat.{1} ℤ) (m : ℤ)
    (hm : ∀ a : A₁, m • a = 0) : m • 𝟙 ((B.weightFunctor q).obj A₁) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  refine (generates_coefficientElement N T B A₁ q n).hom_ext ?_
  rintro U _ ⟨x, a, rfl⟩
  change m • coefficientElement N T B A₁ q n U x a = 0
  have h : coefficientElement N T B A₁ q n U x (m • a) =
      m • coefficientElement N T B A₁ q n U x a := by
    unfold coefficientElement constantElement
    rw [← tensorHom_apply, ← tensorHom_apply, map_zsmul, map_zsmul, map_zsmul]
  rw [← h, hm]
  unfold coefficientElement constantElement
  rw [← tensorHom_apply, map_zero, map_zero, map_zero]

-- Suppose that the tensor product of Nisnevich sheaves is additive in both variables. There is an
-- exchange `τ` of its factors which is its own inverse and sends the tensor of two sections `x` and
-- `y` to that of `y` and `x`. For a symmetric bilinear map `A₁ ⊗ A₁ ⟶ A₂`, the product
-- `A₁(q) ⊗ A₁(q) ⟶ A₂(2q)` preceded by the exchange of the factors with its Koszul sign is chain
-- homotopic to the product itself.
public theorem exists_exchange [N.functor.Additive] [∀ F, (N.functor.obj F).Additive]
    {J : TorusConcatenation A} {M : SingularCycleProduct (S := S) N T J}
    {Z : EilenbergZilberModel N} {V : NegativeTensorComparison N}
    (L : CoefficientMultiplicationSystem N T B M Z V) :
    ∃ τ : N.functor ⟶ N.functor.flip,
      (∀ (F H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ) (x : F.obj.obj U) (y : H.obj.obj U),
        ((τ.app F).app H).hom.app U (tensorElement N F H U x y) = tensorElement N H F U y x) ∧
      (∀ F H : NisModules (k := k), (τ.app F).app H ≫ (τ.app H).app F = 𝟙 _) ∧
      ∀ (A₁ A₂ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₁ →ₗ[ℤ] A₂),
        (∀ a b : A₁, μ (TensorProduct.tmul ℤ a b) = μ (TensorProduct.tmul ℤ b a)) → ∀ q : ℤ,
          Nonempty (Homotopy
            (totalSwap (ComplexShape.up ℤ) τ ((B.weightFunctor q).obj A₁)
              ((B.weightFunctor q).obj A₁) ≫ L.map A₁ A₁ A₂ μ q q) (L.map A₁ A₁ A₂ μ q q)) :=
  ⟨swapNat N, fun F H U x y => swapMap_tensorElement N F H U x y,
    fun F H => swapMap_swapMap N F H, fun A₁ A₂ μ hμ q =>
      nonempty_homotopy_coefficientMultiplication N T B L A₁ A₂ μ hμ q⟩

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

end

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiFunctoriality
public import MathlibExt.AlgebraicGeometry.BettiKunneth.Copower
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# Products of cohomology classes with morphisms of coefficients

For a linear functor `G : C ⥤ D` of abelian categories and a linear family `m` of classes in
`Ext A (G.obj B) n`, the map `pairing G m F` sends `v ⊗ t` to the product of `m v` with the image
under `G` of a morphism `t : B ⟶ F`. It is natural in `F`, and its bijectivity passes from an object
to its copowers when classes and morphisms are supported on finitely many summands.

The file also defines the inverse image `pbExt` of a cohomology class of the constant sheaf. When a
map `p : W ⟶ X` has a closed section `s`, the cohomology of `X` is the cohomology of `W` with
coefficients in the restriction of the constant sheaf to the range of `s`
(`bijective_pbExt_comp_restr`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite CategoryTheory.Abelian
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open MathlibExt.AlgebraicGeometry.BettiFunctoriality

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive

variable {X Y Z W : TopCat.{0}}

namespace IsRestr

variable {F F' F'' G : RationalSheaf Z} {q : F ⟶ F'} {S S' : Set Z}

/-- Two restrictions of a sheaf to the same set differ by an isomorphism of their targets. -/
theorem exists_iso (h : IsRestr q S) {q' : F ⟶ F''} (h' : IsRestr q' S) :
    ∃ r : F' ≅ F'', q ≫ r.hom = q' := by
  obtain ⟨r, hr⟩ := h.exists_desc q' h'.zero
  have h1 := h.of_comp_eq h' subset_rfl hr
  have : IsIso r := by
    apply isIso_of_st
    intro z
    by_cases hz : z ∈ S
    · exact h1.iso z hz
    · exact ⟨0, (h.zero z hz).eq_of_src _ _, (h'.zero z hz).eq_of_src _ _⟩
  exact ⟨asIso r, hr⟩

/-- Composition with an isomorphism on the source keeps a restriction morphism a restriction. -/
theorem iso_comp (h : IsRestr q S) (e : G ≅ F) : IsRestr (e.hom ≫ q) S where
  iso z hz := by
    have := h.iso z hz
    rw [Functor.map_comp]
    infer_instance
  zero := h.zero

end IsRestr

/-- The inverse image of the constant sheaf is the constant sheaf. -/
def unitPb (f : W ⟶ Z) :
    (pb f).obj (rationalConstantSheaf Z) ≅ rationalConstantSheaf W :=
  (constantPullbackIso f).app (ModuleCat.of ℚ ℚ)

/-- The inverse image of a cohomology class of the constant sheaf. -/
def pbExt (f : W ⟶ Z) {n : ℕ}
    (e : Ext (rationalConstantSheaf Z) (rationalConstantSheaf Z) n) :
    Ext (rationalConstantSheaf W) (rationalConstantSheaf W) n :=
  (Ext.mk₀ (unitPb f).inv).comp ((e.mapExactFunctor (pb f)).comp
    (Ext.mk₀ (unitPb f).hom) (add_zero n)) (zero_add n)

/-- The inverse image along the identity is the identity. -/
private def pullbackIdIso (X : TopCat.{0}) : pb (𝟙 X) ≅ 𝟭 (RationalSheaf X) :=
  (pbAdj (𝟙 X)).leftAdjointUniq (Adjunction.id.ofNatIsoRight
    (Iso.refl _ : 𝟭 (RationalSheaf X) ≅ pf (𝟙 X)))

/-- The inverse image along a composition. -/
private def pullbackCompIso (f : W ⟶ Z) (g : Z ⟶ X) :
    pb g ⋙ pb f ≅ pb (f ≫ g) :=
  ((pbAdj g).comp (pbAdj f)).leftAdjointUniq ((pbAdj (f ≫ g)).ofNatIsoRight
    (Iso.refl _ : pf (f ≫ g) ≅ pf f ⋙ pf g))

section Conjugation

universe w w'

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasExt.{w} C]
  [HasExt.{w'} D]

/-- Composition with isomorphisms on both sides is bijective on `Ext`. -/
private theorem bijective_iso_comp_iso {A A' B B' : C} (a : A' ≅ A) (b : B ≅ B') (n : ℕ) :
    Function.Bijective (fun e : Ext A B n =>
      (Ext.mk₀ a.hom).comp (e.comp (Ext.mk₀ b.hom) (add_zero n)) (zero_add n)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun e =>
    (Ext.mk₀ a.inv).comp (e.comp (Ext.mk₀ b.inv) (add_zero n)) (zero_add n), fun e => ?_,
    fun e => ?_⟩
  · dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      b.hom_inv_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, a.inv_hom_id, Ext.mk₀_id_comp]
  · dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      b.inv_hom_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, a.hom_inv_id, Ext.mk₀_id_comp]

/-- The product of a class with a finite sum of morphisms is the sum of the products. -/
theorem comp_mk₀_finsetSum {A B F : C} {ι : Type*} (n : ℕ) (β : Ext A B n) (s : Finset ι)
    (g : ι → (B ⟶ F)) : β.comp (Ext.mk₀ (∑ i ∈ s, g i)) (add_zero n) =
      ∑ i ∈ s, β.comp (Ext.mk₀ (g i)) (add_zero n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Ext.mk₀_add, Ext.comp_add, ih]

private theorem bijective_comp_iso {A B B' : C} (b : B ≅ B') (n : ℕ) :
    Function.Bijective (fun e : Ext A B n => e.comp (Ext.mk₀ b.hom) (add_zero n)) := by
  have h := bijective_iso_comp_iso (Iso.refl A) b n
  simpa using h

/-- If `F ⋙ G` is isomorphic to the identity, then `Ext` over `C` is recovered from its image
under `F`, conjugated by an isomorphism, by applying `G`. -/
private theorem bijective_conj_mapExactFunctor (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (Φ : F ⋙ G ≅ 𝟭 C) {A : C} {A' : D} (u : F.obj A ≅ A') (n : ℕ) :
    Function.Bijective (fun e : Ext A A n =>
      ((Ext.mk₀ u.inv).comp ((e.mapExactFunctor F).comp (Ext.mk₀ u.hom) (add_zero n))
        (zero_add n)).mapExactFunctor G) := by
  have h (e : Ext A A n) :
      ((Ext.mk₀ u.inv).comp ((e.mapExactFunctor F).comp (Ext.mk₀ u.hom) (add_zero n))
        (zero_add n)).mapExactFunctor G =
        (Ext.mk₀ ((G.mapIso u).symm ≪≫ Φ.app A).hom).comp
          (e.comp (Ext.mk₀ ((Φ.app A).symm ≪≫ G.mapIso u).hom) (add_zero n)) (zero_add n) := by
    have h1 := Ext.mapExactFunctor_comp_mk₀_natTransApp e Φ.hom
    rw [Ext.id_mapExactFunctor] at h1
    have h2 : e.mapExactFunctor (F ⋙ G) =
        (Ext.mk₀ (Φ.hom.app A)).comp (e.comp (Ext.mk₀ (Φ.inv.app A)) (add_zero n))
          (zero_add n) := by
      rw [← Ext.comp_assoc_of_third_deg_zero]
      refine Eq.trans ?_ (congrArg (fun y => Ext.comp y (Ext.mk₀ (Φ.inv.app A)) (add_zero n)) h1)
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Φ.hom_inv_id_app]
      exact (Ext.comp_mk₀_id _).symm
    have e1 : ((G.mapIso u).symm ≪≫ Φ.app A).hom = G.map u.inv ≫ Φ.hom.app A := rfl
    have e2 : ((Φ.app A).symm ≪≫ G.mapIso u).hom = Φ.inv.app A ≫ G.map u.hom := rfl
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mapExactFunctor_mk₀, ← Ext.comp_mapExactFunctor, h2, e1, e2, ← Ext.mk₀_comp_mk₀_assoc,
      ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  exact (congrArg Function.Bijective (funext h)).mpr (bijective_iso_comp_iso _ _ n)

/-- Restriction along the unit of an adjunction of exact functors, expressed on `Ext`. -/
private theorem comp_unit_eq_extEquiv {F : D ⥤ C} {G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (adj : F ⊣ G) {A B : D} {n : ℕ} (e : Ext A B n) :
    e.comp (Ext.mk₀ (adj.unit.app B)) (add_zero n) = adj.extEquiv (e.mapExactFunctor F) := by
  rw [Adjunction.extEquiv_apply, ← Ext.comp_mapExactFunctor]
  have h1 := Ext.mapExactFunctor_comp_mk₀_natTransApp e adj.unit
  rwa [Ext.id_mapExactFunctor] at h1

end Conjugation

/-- For a section `s` of `p`, inverse image along `p` followed by inverse image along `s` is
bijective on cohomology classes. -/
private theorem bijective_pbExt_mapExactFunctor {p : W ⟶ X} {s : X ⟶ W} (hs : s ≫ p = 𝟙 X) (n : ℕ) :
    Function.Bijective (fun e : Ext (rationalConstantSheaf X) (rationalConstantSheaf X) n =>
      (pbExt p e).mapExactFunctor (pb s)) :=
  bijective_conj_mapExactFunctor (pb p) (pb s)
    (pullbackCompIso s p ≪≫ eqToIso (congrArg pb hs) ≪≫ pullbackIdIso X) (unitPb p) n

/-- Let `s` be a closed embedding and a section of `p : W ⟶ X`, and let `q` restrict the constant
sheaf of `W` to the range of `s`. Then the inverse image along `p`, followed by `q`, is a bijection
from the cohomology classes of `X` to those of `W` with coefficients in the target of `q`. -/
theorem bijective_pbExt_comp_restr {p : W ⟶ X} {s : X ⟶ W} (hs : s ≫ p = 𝟙 X)
    (hc : Topology.IsClosedEmbedding s) {F : RationalSheaf W} {q : rationalConstantSheaf W ⟶ F}
    (hq : IsRestr q (Set.range s)) (n : ℕ) :
    Function.Bijective (fun e : Ext (rationalConstantSheaf X) (rationalConstantSheaf X) n =>
      (pbExt p e).comp (Ext.mk₀ q) (add_zero n)) := by
  have := pf_preservesFiniteColimits s hc
  obtain ⟨r, hr⟩ := hq.exists_iso (isRestr_unit s hc (rationalConstantSheaf W))
  refine ((bijective_comp_iso r n).of_comp_iff' _).mp ?_
  have h (e : Ext (rationalConstantSheaf X) (rationalConstantSheaf X) n) :
      ((pbExt p e).comp (Ext.mk₀ q) (add_zero n)).comp (Ext.mk₀ r.hom) (add_zero n) =
        (pbAdj s).extEquiv ((pbExt p e).mapExactFunctor (pb s)) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hr]
    exact comp_unit_eq_extEquiv (pbAdj s) (pbExt p e)
  exact (congrArg Function.Bijective (funext h)).mpr ((pbAdj s).extEquiv.bijective.comp
    (bijective_pbExt_mapExactFunctor hs n))

section Pairing

open scoped TensorProduct

universe w w'

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasExt.{w} C]
  [HasExt.{w'} D] {R : Type*} [CommRing R] [Linear R C] [Linear R D]

/-- The action of an exact linear functor on the `Ext` groups of an object with itself, composed
with two given morphisms, as a linear map. -/
def conjExtₗ (F : C ⥤ D) [F.Additive] [F.Linear R] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {A : C} {A' B' : D} (u : A' ⟶ F.obj A) (v : F.obj A ⟶ B') (n : ℕ) :
    Ext A A n →ₗ[R] Ext A' B' n where
  toFun e := (Ext.mk₀ u).comp ((e.mapExactFunctor F).comp (Ext.mk₀ v) (add_zero n)) (zero_add n)
  map_add' e e' := by simp
  map_smul' c e := by simp

/-- The value of `conjExtₗ` at a class `e` is the image of `e` under the functor, composed with the
two given morphisms. -/
theorem conjExtₗ_apply (F : C ⥤ D) [F.Additive] [F.Linear R] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {A : C} {A' B' : D} (u : A' ⟶ F.obj A) (v : F.obj A ⟶ B') (n : ℕ)
    (e : Ext A A n) : conjExtₗ (R := R) F u v n e =
      (Ext.mk₀ u).comp ((e.mapExactFunctor F).comp (Ext.mk₀ v) (add_zero n)) (zero_add n) :=
  rfl

/-- For a linear functor `G` and a linear map `m` from `V` to `Ext A (G.obj B) n`, the linear map
sending `v ⊗ t`, with `t : B ⟶ F`, to the product of `m v` with the image of `t`. -/
def pairing (G : C ⥤ D) [G.Additive] [G.Linear R] {A : D} {B : C} {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module R V] (m : V →ₗ[R] Ext A (G.obj B) n) (F : C) :
    V ⊗[R] (B ⟶ F) →ₗ[R] Ext A (G.obj F) n :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun e t => (m e).comp (Ext.mk₀ (G.map t)) (add_zero n))
    (fun e e' t => by simp)
    (fun c e t => by simp)
    (fun e t t' => by simp [Functor.map_add, Ext.mk₀_add])
    (fun c e t => by simp [Functor.map_smul, Ext.mk₀_smul]))

section

variable (G : C ⥤ D) [G.Additive] [G.Linear R] {A : D} {B : C} {n : ℕ} {V : Type*}
  [AddCommGroup V] [Module R V] (m : V →ₗ[R] Ext A (G.obj B) n)

omit [HasExt.{w} C] in
/-- The pairing sends `e ⊗ t` to the product of `m e` with the image of `t`. -/
theorem pairing_tmul (F : C) (e : V) (t : B ⟶ F) :
    pairing G m F (e ⊗ₜ t) = (m e).comp (Ext.mk₀ (G.map t)) (add_zero n) :=
  rfl

omit [HasExt.{w} C] in
/-- The pairing is natural in the target. -/
theorem pairing_naturality {F F' : C} (g : F ⟶ F') (α : V ⊗[R] (B ⟶ F)) :
    pairing G m F' ((Linear.rightComp R B g).lTensor V α) =
      (pairing G m F α).comp (Ext.mk₀ (G.map g)) (add_zero n) := by
  induction α with
  | tmul e t =>
    rw [LinearMap.lTensor_tmul, pairing_tmul, pairing_tmul, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, ← Functor.map_comp]
    rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, Ext.add_comp]

omit [HasExt.{w} C] in
/-- Bijectivity of the pairing only depends on the target up to isomorphism. -/
theorem bijective_pairing_of_iso {F F' : C} (g : F ≅ F')
    (h : Function.Bijective (pairing G m F)) : Function.Bijective (pairing G m F') := by
  have h1 : Function.Bijective ((Linear.rightComp R B g.hom).lTensor V) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨(Linear.rightComp R B g.inv).lTensor V, ?_, ?_⟩
    · intro x
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : Linear.rightComp R B g.inv ∘ₗ Linear.rightComp R B g.hom = LinearMap.id := by
        ext t; simp
      rw [this, LinearMap.lTensor_id, LinearMap.id_apply]
    · intro x
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : Linear.rightComp R B g.hom ∘ₗ Linear.rightComp R B g.inv = LinearMap.id := by
        ext t; simp
      rw [this, LinearMap.lTensor_id, LinearMap.id_apply]
  have h2 := (bijective_comp_iso (A := A) (G.mapIso g) n).comp h
  rw [← h1.of_comp_iff]
  exact (congrArg Function.Bijective (funext fun α => pairing_naturality G m g.hom α)).mpr h2

omit [HasExt.{w} C] in
/-- Bijectivity of the pairing passes from `Q` to its copowers, as soon as the classes with
coefficients in the image of the copower and the morphisms from `B` to the copower are supported on
finitely many summands. -/
theorem bijective_pairing_cop {Λ : Type} [HasColimitsOfShape (Discrete Λ) C] {Q : C}
    (h : Function.Bijective (pairing G m Q))
    (h₁ : ∀ β : Ext A (G.obj ((cop Λ).obj Q)) n, ∃ s : Finset Λ,
      β.comp (Ext.mk₀ (G.map ((copProj (s : Set Λ)).app Q))) (add_zero n) = β)
    (h₂ : ∀ t : B ⟶ (cop Λ).obj Q, ∃ s : Finset Λ, t ≫ (copProj (s : Set Λ)).app Q = t) :
    Function.Bijective (pairing G m ((cop Λ).obj Q)) := by
  classical
  have key (s : Finset Λ) (α : V ⊗[R] (B ⟶ (cop Λ).obj Q)) :
      (Linear.rightComp R B ((copProj (s : Set Λ)).app Q)).lTensor V α =
        ∑ l ∈ s, (Linear.rightComp R B ((copι Λ l).app Q)).lTensor V
          ((Linear.rightComp R B (copπ l Q)).lTensor V α) := by
    have h1 : Linear.rightComp R B ((copProj (s : Set Λ)).app Q) =
        ∑ l ∈ s, Linear.rightComp R B ((copι Λ l).app Q) ∘ₗ Linear.rightComp R B (copπ l Q) := by
      ext t
      rw [copProj_eq_sum]
      simp [Preadditive.comp_sum]
    have h2 : (∑ l ∈ s, Linear.rightComp R B ((copι Λ l).app Q) ∘ₗ
        Linear.rightComp R B (copπ l Q)).lTensor V = ∑ l ∈ s,
          (Linear.rightComp R B ((copι Λ l).app Q) ∘ₗ
            Linear.rightComp R B (copπ l Q)).lTensor V :=
      map_sum (LinearMap.lTensorHom V) _ _
    rw [h1, h2, LinearMap.sum_apply]
    simp_rw [LinearMap.lTensor_comp, LinearMap.comp_apply]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro α hα
    have h3 (l : Λ) : (Linear.rightComp R B (copπ l Q)).lTensor V α = 0 := by
      apply h.1
      rw [pairing_naturality, hα, Ext.zero_comp, map_zero]
    have h4 : ∃ s : Finset Λ,
        (Linear.rightComp R B ((copProj (s : Set Λ)).app Q)).lTensor V α = α := by
      have hmono (s t : Finset Λ) (hst : s ⊆ t) (a : V ⊗[R] (B ⟶ (cop Λ).obj Q))
          (ha : (Linear.rightComp R B ((copProj (s : Set Λ)).app Q)).lTensor V a = a) :
          (Linear.rightComp R B ((copProj (t : Set Λ)).app Q)).lTensor V a = a := by
        have h5 : Linear.rightComp R B ((copProj (t : Set Λ)).app Q) ∘ₗ
            Linear.rightComp R B ((copProj (s : Set Λ)).app Q) =
              Linear.rightComp R B ((copProj (s : Set Λ)).app Q) := by
          ext u
          simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc]
          rw [copProj_comp_copProj (by exact_mod_cast hst)]
        have h6 := congrArg (fun f => f.lTensor V a) h5
        rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ha] at h6
        exact h6
      clear hα h3
      induction α with
      | tmul e t =>
        obtain ⟨s, hs⟩ := h₂ t
        exact ⟨s, by rw [LinearMap.lTensor_tmul, Linear.rightComp_apply, hs]⟩
      | add a b ha hb =>
        obtain ⟨s, hs⟩ := ha
        obtain ⟨t, ht⟩ := hb
        exact ⟨s ∪ t, by rw [map_add, hmono s _ Finset.subset_union_left a hs,
          hmono t _ Finset.subset_union_right b ht]⟩
    obtain ⟨s, hs⟩ := h4
    rw [← hs, key]
    exact Finset.sum_eq_zero fun l _ => by rw [h3 l, map_zero]
  · intro β
    obtain ⟨s, hs⟩ := h₁ β
    choose a ha using fun l => h.2 (β.comp (Ext.mk₀ (G.map (copπ l Q))) (add_zero n))
    refine ⟨∑ l ∈ s, (Linear.rightComp R B ((copι Λ l).app Q)).lTensor V (a l), ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ hs
    rw [copProj_eq_sum, Functor.map_sum, comp_mk₀_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine (pairing_naturality G m (F := Q) ((copι Λ l).app Q) (a l)).trans ?_
    rw [ha, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp]

end

end Pairing

end MathlibExt.AlgebraicGeometry.BettiKunneth

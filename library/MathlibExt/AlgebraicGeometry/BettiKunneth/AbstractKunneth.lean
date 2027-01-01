/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.CupMap
public import MathlibExt.AlgebraicGeometry.BettiKunneth.DerivedComparison

/-!
# The abstract Künneth theorem

Let `G₁ : C' ⥤ D` and `G₀ : C ⥤ D` be exact linear functors of abelian categories sending an object
`B'` of `C'` and an object `B` of `C` to the same object `A` of `D`, up to isomorphism. The cup
product map `cupMap` attached to their derived functors goes from the sum of the tensor products of
`Hom(B', B'⟦i⟧)` and `Hom(B, B⟦n - i⟧)` for `i ≤ d` to `Hom(A, A⟦n⟧)`.

This map is bijective for every integer `n` under three assumptions (`bijective_cupMap`):

* the self-`Ext` modules of `B'` are flat over the coefficient ring;
* they vanish above degree `d`;
* every object of `C` embeds into an object without higher `Ext` groups from `B` for which the edge
  pairings with the classes coming from `B'` are bijective in all degrees.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian
open DerivedCategory
open scoped TensorProduct

universe w₁ w₂ w₃ w₄

variable {R : Type*} [CommRing R] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasExt.{w₃} C] [HasExt.{w₄} D]
  [Linear R C] [Linear R D] (G₀ : C ⥤ D) [G₀.Additive] [G₀.Linear R] [PreservesFiniteLimits G₀]
  [PreservesFiniteColimits G₀] {A : D} {B : C}

/-- The image in the derived category of the object `B` placed in degree zero, identified with `A`
placed in degree zero. -/
def unitIso (u : G₀.obj B ≅ A) :
    G₀.mapDerivedCategory.obj ((singleFunctor C 0).obj B) ≅ (singleFunctor D 0).obj A :=
  (G₀.mapDerivedCategorySingleFunctor 0).app B ≪≫ (singleFunctor D 0).mapIso u

omit [HasExt.{w₃} C] [HasExt.{w₄} D] in
private theorem shiftObjIso_hom_comp (u : G₀.obj B ≅ A) (n : ℤ) :
    (shiftObjIso G₀ B n).hom ≫ ((singleFunctor D 0).map u.hom)⟦n⟧' =
      (G₀.mapDerivedCategory.commShiftIso n).hom.app _ ≫ (unitIso G₀ u).hom⟦n⟧' := by
  simp [shiftObjIso, unitIso]

omit [HasExt.{w₃} C] [HasExt.{w₄} D] in
private theorem shiftObjIso_inv_eq (u : G₀.obj B ≅ A) (n : ℤ) :
    (shiftObjIso G₀ B n).inv = ((singleFunctor D 0).map u.hom)⟦n⟧' ≫ (unitIso G₀ u).inv⟦n⟧' ≫
      (G₀.mapDerivedCategory.commShiftIso n).inv.app _ := by
  have h1 := shiftObjIso_hom_comp G₀ u n
  rw [← cancel_epi (shiftObjIso G₀ B n).hom, Iso.hom_inv_id, reassoc_of% h1,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact ((G₀.mapDerivedCategory.commShiftIso n).hom_inv_id_app _).symm

/-- Composition with a class of degree `j`, on the source of the total pairing. -/
private def shiftCls (R : Type*) [CommRing R] {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w₁} C] [Linear R C] (B : C) {i j n : ℤ} (h : j + i = n) :
    ((singleFunctor C 0).obj B ⟶ shiftObj B j) →ₗ[R] (shiftObj B i ⟶ shiftObj B n) where
  toFun b := b⟦i⟧' ≫ (shiftFunctorAdd' (DerivedCategory C) j i n h).inv.app _
  map_add' b b' := by simp [Functor.map_add]
  map_smul' c b := by simp [Functor.map_smul]

private theorem bijective_shiftCls (R : Type*) [CommRing R] {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w₁} C] [Linear R C] (B : C) {i j n : ℤ} (h : j + i = n) :
    Function.Bijective (shiftCls R B h) := by
  constructor
  · intro b b' hb
    exact (shiftFunctor _ i).map_injective ((cancel_mono _).mp hb)
  · intro t
    obtain ⟨b, hb⟩ := (shiftFunctor (DerivedCategory C) i).map_surjective
      (t ≫ (shiftFunctorAdd' (DerivedCategory C) j i n h).hom.app _)
    refine ⟨b, ?_⟩
    change b⟦i⟧' ≫ _ = t
    rw [hb, Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id t

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  (m : ∀ i, V i →ₗ[R] Ext A (G₀.obj B) i)

/-- **Künneth, in cup product form.** Under the assumptions of `bijective_totalPairing`, the map
sending `v ⊗ b` to the product of the class of `v` with the inverse image of `b` is bijective. -/
private theorem bijective_of_cup [∀ i, Module.Flat R (V i)] (d : ℕ)
    (hV : ∀ i, d < i → ∀ v : V i, v = 0)
    (hres : ∀ F : C, ∃ (I Q : C) (i : F ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ (∀ (k : ℕ) (e : Ext B I (k + 1)), e = 0) ∧
        ∀ k, Function.Bijective (pairing G₀ (m k) I))
    (u : G₀.obj B ≅ A) (n : ℤ)
    (Φ : (∀ i : Fin (d + 1), V i ⊗[R]
      ((singleFunctor C 0).obj B ⟶ shiftObj B (n - ((i : ℕ) : ℤ)))) →ₗ[R]
        ((singleFunctor D 0).obj A ⟶ shiftObj A n))
    (hΦ : ∀ (i : Fin (d + 1)) (v : V i)
      (b : (singleFunctor C 0).obj B ⟶ shiftObj B (n - ((i : ℕ) : ℤ))),
      Φ (Pi.single i (v ⊗ₜ b)) =
        ShiftedHom.comp ((m i v).hom ≫ ((singleFunctor D 0).map u.hom)⟦((i : ℕ) : ℤ)⟧')
          (pullCls G₀.mapDerivedCategory (unitIso G₀ u) _ b) (sub_add_cancel n _)) :
    Function.Bijective Φ := by
  classical
  let T : (∀ i : Fin (d + 1), V i ⊗[R]
      ((singleFunctor C 0).obj B ⟶ shiftObj B (n - ((i : ℕ) : ℤ)))) →ₗ[R]
      (∀ i : Fin (d + 1), V i ⊗[R] (shiftObj B ((i : ℕ) : ℤ) ⟶ shiftObj B n)) :=
    LinearMap.pi fun i => (shiftCls R B (sub_add_cancel n ((i : ℕ) : ℤ))).lTensor (V i) ∘ₗ
      LinearMap.proj i
  have hT : Function.Bijective T := by
    have h1 (i : Fin (d + 1)) : Function.Bijective
        ((shiftCls R B (sub_add_cancel n ((i : ℕ) : ℤ))).lTensor (V i)) :=
      ⟨Module.Flat.lTensor_preserves_injective_linearMap _ (bijective_shiftCls R B _).1,
        LinearMap.lTensor_surjective _ (bijective_shiftCls R B _).2⟩
    constructor
    · intro α α' h
      exact funext fun i => (h1 i).1 (congrFun h i)
    · intro α
      choose β hβ using fun i => (h1 i).2 (α i)
      exact ⟨β, funext hβ⟩
  let e := shiftObjIso G₀ B n ≪≫ (shiftFunctor _ n).mapIso ((singleFunctor D 0).mapIso u)
  let E : ((singleFunctor D 0).obj A ⟶ G₀.mapDerivedCategory.obj (shiftObj B n)) →ₗ[R]
      ((singleFunctor D 0).obj A ⟶ shiftObj A n) := Linear.rightComp R _ e.hom
  have hE : Function.Bijective E := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun f => f ≫ e.inv, fun f => ?_, fun f => ?_⟩
    · simp [E]
    · simp [E]
  have h := hE.comp ((bijective_totalPairing G₀ m d hV hres n B).comp hT)
  have hΦ' : Φ =
      E ∘ₗ totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) (shiftObj B n) ∘ₗ T := by
    refine LinearMap.pi_ext' fun i => TensorProduct.ext' fun v b => ?_
    refine (hΦ i v b).trans ?_
    let t := shiftCls R B (sub_add_cancel n ((i : ℕ) : ℤ)) b
    have h1 : totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) (shiftObj B n)
        (T (Pi.single i (v ⊗ₜ b))) = derivedCls G₀ m d i v ≫ G₀.mapDerivedCategory.map t := by
      rw [totalPairing_apply]
      refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_).trans ?_
      · have h2 : T (Pi.single i (v ⊗ₜ b)) j = 0 := by
          have h0 : (Pi.single i (v ⊗ₜ[R] b) : ∀ i : Fin (d + 1), V i ⊗[R]
              ((singleFunctor C 0).obj B ⟶ shiftObj B (n - ((i : ℕ) : ℤ)))) j = 0 :=
            Pi.single_eq_of_ne hj _
          exact (congrArg ((shiftCls R B (sub_add_cancel n ((j : ℕ) : ℤ))).lTensor (V j)) h0).trans
            (map_zero _)
        rw [h2, map_zero]
      · have h2 : T (Pi.single i (v ⊗ₜ b)) i = v ⊗ₜ t := by
          have h0 : (Pi.single i (v ⊗ₜ[R] b) : ∀ i : Fin (d + 1), V i ⊗[R]
              ((singleFunctor C 0).obj B ⟶ shiftObj B (n - ((i : ℕ) : ℤ)))) i = v ⊗ₜ b :=
            Pi.single_eq_same _ _
          exact congrArg ((shiftCls R B (sub_add_cancel n ((i : ℕ) : ℤ))).lTensor (V i)) h0
        rw [h2, homPairing_tmul]
    refine Eq.trans ?_ (congrArg E h1).symm
    change _ = (derivedCls G₀ m d i v ≫ G₀.mapDerivedCategory.map t) ≫ e.hom
    have h3 : e.hom = (G₀.mapDerivedCategory.commShiftIso n).hom.app _ ≫
        (unitIso G₀ u).hom⟦n⟧' := shiftObjIso_hom_comp G₀ u n
    have h4 := commShiftIso_inv_comp_map_comp_hom G₀.mapDerivedCategory
      (sub_add_cancel n ((i : ℕ) : ℤ)) b
    have h5 : ((unitIso G₀ u).hom⟦n - ((i : ℕ) : ℤ)⟧')⟦((i : ℕ) : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory D) (n - ((i : ℕ) : ℤ)) ((i : ℕ) : ℤ) n
          (sub_add_cancel n _)).inv.app _ =
        (shiftFunctorAdd' (DerivedCategory D) (n - ((i : ℕ) : ℤ)) ((i : ℕ) : ℤ) n
          (sub_add_cancel n _)).inv.app _ ≫ (unitIso G₀ u).hom⟦n⟧' :=
      (shiftFunctorAdd' (DerivedCategory D) (n - ((i : ℕ) : ℤ)) ((i : ℕ) : ℤ) n
          (sub_add_cancel n _)).inv.naturality (unitIso G₀ u).hom
    have h7 : pullCls G₀.mapDerivedCategory (unitIso G₀ u) (n - ((i : ℕ) : ℤ)) b =
        (unitIso G₀ u).inv ≫ (G₀.mapDerivedCategory.map b ≫
          (G₀.mapDerivedCategory.commShiftIso _).hom.app _) ≫ (unitIso G₀ u).hom⟦_⟧' := by
      rw [pullCls, Category.assoc]
    rw [h3, derivedCls_apply, shiftObjIso_inv_eq G₀ u, ShiftedHom.comp, h7,
      Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [h5]
    refine congrArg ((m i v).hom ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    have h6 := congrArg (· ≫ (unitIso G₀ u).hom⟦n⟧') h4
    simp only [Category.assoc] at h6
    exact h6.symm
  rw [hΦ']
  exact h

section CupMap

universe w₅ w₆

variable {C' : Type*} [Category* C'] [Abelian C'] [HasDerivedCategory.{w₅} C'] [HasExt.{w₆} C']
  [Linear R C'] (G₁ : C' ⥤ D) [G₁.Additive] [G₁.Linear R] [PreservesFiniteLimits G₁]
  [PreservesFiniteColimits G₁] {B' : C'}

omit [HasExt.{w₃} C] [Abelian C] [HasDerivedCategory.{w₁} C] [Linear R C] [G₀.Additive]
  [G₀.Linear R] [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀] in
/-- The inverse image of an `Ext` class, computed in the derived category. -/
private theorem conjExtₗ_hom_comp (u₁ : G₁.obj B' ≅ A) (u : G₀.obj B ≅ A) (i : ℕ)
    (e : Ext B' B' i) :
    (conjExtₗ (R := R) G₁ u₁.inv (u₁.hom ≫ u.inv) i e).hom ≫
      ((singleFunctor D 0).map u.hom)⟦(i : ℤ)⟧' =
        pullCls G₁.mapDerivedCategory (unitIso G₁ u₁) i e.hom := by
  have h1 : (conjExtₗ (R := R) G₁ u₁.inv (u₁.hom ≫ u.inv) i e).hom =
      (singleFunctor D 0).map u₁.inv ≫ (e.mapExactFunctor G₁).hom ≫
        ((singleFunctor D 0).map (u₁.hom ≫ u.inv))⟦(i : ℤ)⟧' := by
    rw [conjExtₗ_apply, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Ext.comp_hom,
      Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  have h2 : ((singleFunctor D 0).map (u₁.hom ≫ u.inv))⟦(i : ℤ)⟧' ≫
      ((singleFunctor D 0).map u.hom)⟦(i : ℤ)⟧' = ((singleFunctor D 0).map u₁.hom)⟦(i : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, u.inv_hom_id, Category.comp_id]
  have h3 : (unitIso G₁ u₁).hom⟦(i : ℤ)⟧' =
      ((G₁.mapDerivedCategorySingleFunctor 0).hom.app B')⟦(i : ℤ)⟧' ≫
        ((singleFunctor D 0).map u₁.hom)⟦(i : ℤ)⟧' :=
    (shiftFunctor (DerivedCategory D) (i : ℤ)).map_comp _ _
  have h4 : (unitIso G₁ u₁).inv = (singleFunctor D 0).map u₁.inv ≫
      (G₁.mapDerivedCategorySingleFunctor 0).inv.app B' := rfl
  rw [h1, Category.assoc, Category.assoc, h2, Ext.mapExactFunctor_hom, pullCls, h3, h4,
    ShiftedHom.map]
  simp only [Category.assoc]

omit [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasExt.{w₃} C]
  [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀] in
private theorem pairing_comp_linearEquiv {V V' : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup V']
    [Module R V'] {n : ℕ} (m : V →ₗ[R] Ext A (G₀.obj B) n) (e : V' ≃ₗ[R] V) {F : C}
    (h : Function.Bijective (pairing G₀ m F)) :
    Function.Bijective (pairing G₀ (m ∘ₗ e.toLinearMap) F) := by
  have h1 : pairing G₀ (m ∘ₗ e.toLinearMap) F =
      pairing G₀ m F ∘ₗ (LinearEquiv.rTensor (B ⟶ F) e).toLinearMap :=
    TensorProduct.ext' fun v t => rfl
  rw [h1]
  exact h.comp (LinearEquiv.rTensor (B ⟶ F) e).bijective

/-- **The abstract Künneth theorem.** Let `G₁ : C' ⥤ D` and `G₀ : C ⥤ D` be exact linear functors
with isomorphisms `G₁.obj B' ≅ A` and `G₀.obj B ≅ A`. Assume that the morphisms from `B'` to its
shifts form flat modules, that `B'` has no self-extensions above degree `d`, and that every object
of `C` embeds into an object without higher `Ext` groups from `B` for which the edge pairings with
the classes coming from `B'` are bijective in all degrees. Then the cup product map is bijective for
every integer `n`. -/
theorem bijective_cupMap
    [∀ i : ℕ, Module.Flat R ((singleFunctor C' 0).obj B' ⟶ shiftObj B' (i : ℤ))]
    (u₁ : G₁.obj B' ≅ A) (u : G₀.obj B ≅ A) (d : ℕ)
    (hd : ∀ i, d < i → ∀ e : Ext B' B' i, e = 0)
    (hres : ∀ F : C, ∃ (I Q : C) (i : F ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ (∀ (k : ℕ) (e : Ext B I (k + 1)), e = 0) ∧
        ∀ k, Function.Bijective
          (pairing G₀ (conjExtₗ (R := R) (A := B') G₁ u₁.inv (u₁.hom ≫ u.inv) k) I)) (n : ℤ) :
    Function.Bijective (cupMap R G₁.mapDerivedCategory G₀.mapDerivedCategory (unitIso G₁ u₁)
      (unitIso G₀ u) d n) := by
  let V (i : ℕ) := (singleFunctor C' 0).obj B' ⟶ shiftObj B' (i : ℤ)
  let e (i : ℕ) : V i ≃ₗ[R] Ext B' B' i := (Ext.homLinearEquiv (R := R)).symm
  refine bijective_of_cup (V := V) G₀
    (fun i => conjExtₗ (R := R) G₁ u₁.inv (u₁.hom ≫ u.inv) i ∘ₗ (e i).toLinearMap) d ?_ ?_ u n _ ?_
  · intro i hi v
    exact (e i).injective ((hd i hi _).trans (map_zero _).symm)
  · intro F
    obtain ⟨I, Q, i, p, w, hS, hI, hb⟩ := hres F
    exact ⟨I, Q, i, p, w, hS, hI, fun k => pairing_comp_linearEquiv G₀ _ (e k) (hb k)⟩
  · intro i v b
    rw [cupMap_single]
    refine congrArg (fun a => ShiftedHom.comp a
      (pullCls G₀.mapDerivedCategory (unitIso G₀ u) _ b) (sub_add_cancel n _)) ?_
    refine Eq.trans ?_ (conjExtₗ_hom_comp (R := R) G₀ G₁ u₁ u i (e i v)).symm
    exact congrArg (pullCls G₁.mapDerivedCategory (unitIso G₁ u₁) _)
      ((Ext.homLinearEquiv (R := R)).apply_symm_apply v).symm

end CupMap

end MathlibExt.AlgebraicGeometry.BettiKunneth

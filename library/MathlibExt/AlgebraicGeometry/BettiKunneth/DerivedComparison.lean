/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.TotalPairing
public import MathlibExt.AlgebraicGeometry.BettiKunneth.Edge
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# From an edge map to all degrees, in the derived category

Let `G₀ : C ⥤ D` be an exact linear functor of abelian categories, let `A` be an object of `D` and
`B` an object of `C`, and let `m i` be linear maps from flat modules `V i` to `Ext A (G₀.obj B) i`,
with `V i = 0` for `i` above some `d`. Seen in the derived category, they define a total pairing
with values in the morphisms from `A` to the image of `F⟦n⟧`, for every object `F` of `C` and every
integer `n`.

Suppose that every object of `C` embeds into an object `I` without higher `Ext` groups from `B` for
which all the maps `pairing G₀ (m i) I` are bijective. Then the total pairing is bijective for all
`F` and `n` (`bijective_totalPairing`). The proof is an induction on `n` that uses the five lemma.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian
open DerivedCategory
open scoped TensorProduct

universe w₁ w₂ w₃ w₄

variable {R : Type*} [CommRing R] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasExt.{w₃} C] [HasExt.{w₄} D]
  [Linear R C] [Linear R D]

/-- The object `F`, placed in degree zero and shifted by `n`. -/
abbrev shiftObj (F : C) (n : ℤ) : DerivedCategory C := ((singleFunctor C 0).obj F)⟦n⟧

omit [HasExt.{w₃} C] in
private theorem hom_shiftObj_eq_zero_of_lt {B F : C} {i n : ℤ} (h : n < i)
    (t : shiftObj B i ⟶ shiftObj F n) : t = 0 := by
  have : TStructure.t.IsLE (shiftObj B i) (-i) := TStructure.t.isLE_shift _ 0 i (-i) (by omega)
  have : TStructure.t.IsGE (shiftObj F n) (-n) := TStructure.t.isGE_shift _ 0 n (-n) (by omega)
  exact TStructure.t.zero t (-i) (-n) (by omega)

private theorem hom_shiftObj_eq_zero_of_ext {B F : C} (hF : ∀ (k : ℕ) (e : Ext B F (k + 1)), e = 0)
    {i n : ℤ} (h : i < n) (t : shiftObj B i ⟶ shiftObj F n) : t = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k + 1 : ℕ) : ℤ) + i = n :=
    ⟨(n - i - 1).toNat, by omega⟩
  let a := (shiftFunctorAdd' (DerivedCategory C) _ i n hk).app ((singleFunctor C 0).obj F)
  obtain ⟨t', ht'⟩ := (shiftFunctor (DerivedCategory C) i).map_surjective (t ≫ a.hom)
  obtain ⟨e, rfl⟩ := Ext.homEquiv.surjective t'
  have h1 : t ≫ a.hom = 0 := by
    rw [← ht', hF k e]
    have h2 : Ext.homEquiv (0 : Ext B F (k + 1)) = 0 := Ext.zero_hom B F (k + 1)
    rw [h2, Functor.map_zero]
  rw [← cancel_mono a.hom, h1, zero_comp]

section

variable (R)

/-- Placing a morphism in degree zero and shifting it, as a linear map. -/
private def shiftHom (B F : C) (n : ℤ) : (B ⟶ F) →ₗ[R] (shiftObj B n ⟶ shiftObj F n) where
  toFun t := ((singleFunctor C 0).map t)⟦n⟧'
  map_add' t t' := by simp [Functor.map_add]
  map_smul' c t := by simp [Functor.map_smul]

omit [HasExt.{w₃} C] in
private theorem bijective_shiftHom (B F : C) (n : ℤ) : Function.Bijective (shiftHom R B F n) :=
  ⟨fun _ _ h => (singleFunctor C 0).map_injective ((shiftFunctor _ n).map_injective h),
    fun t => by
      obtain ⟨t', rfl⟩ := (shiftFunctor _ n).map_surjective t
      obtain ⟨t'', rfl⟩ := (singleFunctor C 0).map_surjective t'
      exact ⟨t'', rfl⟩⟩

end

variable (G₀ : C ⥤ D) [G₀.Additive] [G₀.Linear R] [PreservesFiniteLimits G₀]
  [PreservesFiniteColimits G₀] {A : D} {B : C} {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module R (V i)] (m : ∀ i, V i →ₗ[R] Ext A (G₀.obj B) i)

/-- The derived functor of an exact functor commutes with `shiftObj`. -/
def shiftObjIso (F : C) (n : ℤ) :
    G₀.mapDerivedCategory.obj (shiftObj F n) ≅ shiftObj (G₀.obj F) n :=
  (G₀.mapDerivedCategory.commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso ((G₀.mapDerivedCategorySingleFunctor 0).app F)

omit [HasExt.{w₃} C] [HasExt.{w₄} D] [Linear R C] [Linear R D] [G₀.Linear R] in
private theorem shiftObjIso_naturality {F F' : C} (t : F ⟶ F') (n : ℤ) :
    G₀.mapDerivedCategory.map (((singleFunctor C 0).map t)⟦n⟧') ≫ (shiftObjIso G₀ F' n).hom =
      (shiftObjIso G₀ F n).hom ≫ ((singleFunctor D 0).map (G₀.map t))⟦n⟧' := by
  have h1 := (G₀.mapDerivedCategory.commShiftIso n).hom.naturality ((singleFunctor C 0).map t)
  have h2 := (G₀.mapDerivedCategorySingleFunctor 0).hom.naturality t
  dsimp [shiftObjIso] at h1 h2 ⊢
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← Functor.map_comp, h2,
    Functor.map_comp]

/-- The classes `m`, as morphisms in the derived category. -/
def derivedCls (d : ℕ) (i : Fin (d + 1)) : V i →ₗ[R]
    ((singleFunctor D 0).obj A ⟶ G₀.mapDerivedCategory.obj (shiftObj B ((i : ℕ) : ℤ))) :=
  Linear.rightComp R _ (shiftObjIso G₀ B ((i : ℕ) : ℤ)).inv ∘ₗ
    (Ext.homLinearEquiv (R := R)).toLinearMap ∘ₗ m i

omit [HasExt.{w₃} C] [Linear R C] [G₀.Linear R] in
/-- The morphism `derivedCls G₀ m d i v` is the class `m i v`, followed by the identification of the
shifted image of `B` with the image of the shift of `B`. -/
theorem derivedCls_apply (d : ℕ) (i : Fin (d + 1)) (v : V i) :
    derivedCls G₀ m d i v = (m i v).hom ≫ (shiftObjIso G₀ B ((i : ℕ) : ℤ)).inv := rfl

omit [HasExt.{w₃} C] in
private theorem homPairing_derivedCls (d : ℕ) (i : Fin (d + 1)) (F : C) (α : V i ⊗[R] (B ⟶ F)) :
    homPairing G₀.mapDerivedCategory (derivedCls G₀ m d) i (shiftObj F ((i : ℕ) : ℤ))
      ((shiftHom R B F ((i : ℕ) : ℤ)).lTensor _ α) ≫ (shiftObjIso G₀ F ((i : ℕ) : ℤ)).hom =
        (pairing G₀ (m i) F α).hom := by
  induction α with
  | tmul v t =>
    rw [LinearMap.lTensor_tmul, homPairing_tmul, pairing_tmul, derivedCls_apply, Ext.comp_hom,
      Ext.mk₀_hom, ShiftedHom.comp_mk₀, Category.assoc, Category.assoc]
    have h := shiftObjIso_naturality G₀ t ((i : ℕ) : ℤ)
    refine congrArg ((m i v).hom ≫ ·) ?_
    refine (congrArg ((shiftObjIso G₀ B ((i : ℕ) : ℤ)).inv ≫ ·) h).trans ?_
    rw [Iso.inv_hom_id_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, Preadditive.add_comp, ha, hb, Ext.add_hom]

private theorem tensor_eq_zero_of_subsingleton {V M : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] (hM : ∀ x : M, x = 0) (α : V ⊗[R] M) : α = 0 := by
  induction α with
  | tmul v x => rw [hM x, TensorProduct.tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

private theorem tensor_eq_zero_of_subsingleton' {V M : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] (hV : ∀ v : V, v = 0) (α : V ⊗[R] M) : α = 0 := by
  induction α with
  | tmul v x => rw [hV v, TensorProduct.zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

omit [HasExt.{w₄} D] in
private theorem hom_single_shiftObj_eq_zero_of_neg {A F : D} {n : ℤ} (h : n < 0)
    (t : (singleFunctor D 0).obj A ⟶ shiftObj F n) : t = 0 := by
  have : TStructure.t.IsGE (shiftObj F n) (-n) := TStructure.t.isGE_shift _ 0 n (-n) (by omega)
  exact TStructure.t.zero t 0 (-n) (by omega)

omit [HasExt.{w₃} C] in
/-- In negative degrees, both sides of the total pairing vanish. -/
private theorem bijective_totalPairing_of_neg (d : ℕ) (F : C) {n : ℤ} (hn : n < 0) :
    Function.Bijective (totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) (shiftObj F n)) := by
  have h1 (α : ∀ i : Fin (d + 1), V i ⊗[R] (shiftObj B ((i : ℕ) : ℤ) ⟶ shiftObj F n)) : α = 0 :=
    funext fun i => tensor_eq_zero_of_subsingleton
      (fun t => hom_shiftObj_eq_zero_of_lt (by omega) t) (α i)
  refine ⟨fun α α' _ => (h1 α).trans (h1 α').symm, fun f => ⟨0, ?_⟩⟩
  rw [map_zero, ← cancel_mono (shiftObjIso G₀ F n).hom, zero_comp]
  exact (hom_single_shiftObj_eq_zero_of_neg hn _).symm

omit [HasExt.{w₃} C] in
private theorem bijective_homPairing_derivedCls [∀ i, Module.Flat R (V i)] (d : ℕ)
    (i : Fin (d + 1)) {F : C}
    (h : Function.Bijective (pairing G₀ (m i) F)) :
    Function.Bijective (homPairing G₀.mapDerivedCategory (derivedCls G₀ m d) i
      (shiftObj F ((i : ℕ) : ℤ))) := by
  have hs := bijective_shiftHom R B F ((i : ℕ) : ℤ)
  have h1 : Function.Bijective ((shiftHom R B F ((i : ℕ) : ℤ)).lTensor (V i)) :=
    ⟨Module.Flat.lTensor_preserves_injective_linearMap _ hs.1, LinearMap.lTensor_surjective _ hs.2⟩
  have h2 : Function.Bijective (fun f : (singleFunctor D 0).obj A ⟶
      G₀.mapDerivedCategory.obj (shiftObj F ((i : ℕ) : ℤ)) =>
        f ≫ (shiftObjIso G₀ F ((i : ℕ) : ℤ)).hom) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun f => f ≫ (shiftObjIso G₀ F ((i : ℕ) : ℤ)).inv, fun f => ?_, fun f => ?_⟩
    · simp
    · simp
  have h3 : Function.Bijective (fun α => (pairing G₀ (m i) F α).hom) :=
    Ext.homEquiv.bijective.comp h
  rw [← h1.of_comp_iff, ← h2.of_comp_iff']
  exact (congrArg Function.Bijective
    (funext fun α => homPairing_derivedCls G₀ m d i F α)).mpr h3

/-- The total pairing is bijective for the objects without higher `Ext` groups from `B` on which
the edge pairings are bijective. -/
private theorem bijective_totalPairing_of_acyclic [∀ i, Module.Flat R (V i)] (d : ℕ)
    (hV : ∀ i, d < i → ∀ v : V i, v = 0) {I : C}
    (hI : ∀ (k : ℕ) (e : Ext B I (k + 1)), e = 0)
    (hb : ∀ i, Function.Bijective (pairing G₀ (m i) I)) (n : ℤ) :
    Function.Bijective (totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) (shiftObj I n)) := by
  classical
  rcases lt_or_ge n 0 with hn | hn
  · exact bijective_totalPairing_of_neg G₀ m d I hn
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have h0 (i : Fin (d + 1)) (hi : (i : ℕ) ≠ n)
      (x : V i ⊗[R] (shiftObj B ((i : ℕ) : ℤ) ⟶ shiftObj I n)) : x = 0 := by
    refine tensor_eq_zero_of_subsingleton (fun t => ?_) x
    rcases lt_or_gt_of_ne hi with h | h
    · exact hom_shiftObj_eq_zero_of_ext hI (by exact_mod_cast h) t
    · exact hom_shiftObj_eq_zero_of_lt (by exact_mod_cast h) t
  rcases le_or_gt n d with hd | hd
  · let i₀ : Fin (d + 1) := ⟨n, by omega⟩
    have h1 := bijective_homPairing_derivedCls G₀ m d i₀ (hb n)
    have h2 (α : ∀ i : Fin (d + 1), V i ⊗[R] (shiftObj B ((i : ℕ) : ℤ) ⟶ shiftObj I n)) :
        totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) (shiftObj I n) α =
          homPairing G₀.mapDerivedCategory (derivedCls G₀ m d) i₀ (shiftObj I n) (α i₀) := by
      rw [totalPairing_apply]
      refine Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _) fun i _ hi => ?_
      rw [h0 i (fun h => hi (Fin.ext h)) (α i), map_zero]
    constructor
    · intro α α' h
      rw [h2, h2] at h
      funext i
      by_cases hi : i = i₀
      · subst hi
        exact h1.1 h
      · have hi' : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
        rw [h0 i hi' (α i), h0 i hi' (α' i)]
    · intro f
      obtain ⟨x, hx⟩ := h1.2 f
      refine ⟨Pi.single i₀ x, ?_⟩
      rw [h2, Pi.single_eq_same]
      exact hx
  · have h1 (α : ∀ i : Fin (d + 1), V i ⊗[R] (shiftObj B ((i : ℕ) : ℤ) ⟶ shiftObj I n)) : α = 0 :=
      funext fun i => h0 i (by omega) (α i)
    refine ⟨fun α α' _ => (h1 α).trans (h1 α').symm, fun f => ⟨0, ?_⟩⟩
    rw [map_zero, ← cancel_mono (shiftObjIso G₀ I n).hom, zero_comp]
    obtain ⟨e, he⟩ := Ext.homEquiv.surjective (f ≫ (shiftObjIso G₀ I n).hom)
    obtain ⟨α, rfl⟩ := (hb n).2 e
    rw [← he, tensor_eq_zero_of_subsingleton' (hV n hd) α, map_zero]
    exact (Ext.zero_hom _ _ _).symm

omit [HasExt.{w₃} C] in
/-- A short exact sequence gives a distinguished triangle on the shifted objects. -/
private theorem exists_triangle_shiftObj {F I Q : C} {i : F ⟶ I} {p : I ⟶ Q} {w : i ≫ p = 0}
    (hS : (ShortComplex.mk i p w).ShortExact) (n : ℤ) :
    ∃ (f : shiftObj F n ⟶ shiftObj I n) (g : shiftObj I n ⟶ shiftObj Q n)
      (h : shiftObj Q n ⟶ (shiftObj F n)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory C) :=
  ⟨_, _, _, Triangle.shift_distinguished _ hS.singleTriangle_distinguished n⟩

/-- **From the edge map to all degrees.** Let `G₀` be an exact linear functor. Assume that the
modules `V i` are flat and vanish for `i > d`, and that every object of `C` embeds into an object
without higher `Ext` groups from `B` for which the edge pairings are bijective in all degrees. Then
the total pairing is bijective for every object `F` of `C` and every shift `n`. -/
theorem bijective_totalPairing [∀ i, Module.Flat R (V i)] (d : ℕ)
    (hV : ∀ i, d < i → ∀ v : V i, v = 0)
    (hres : ∀ F : C, ∃ (I Q : C) (i : F ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ (∀ (k : ℕ) (e : Ext B I (k + 1)), e = 0) ∧
        ∀ k, Function.Bijective (pairing G₀ (m k) I)) (n : ℤ) (F : C) :
    Function.Bijective (totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) (shiftObj F n)) := by
  let e (F : C) (n : ℤ) : (shiftObj F n)⟦(1 : ℤ)⟧ ≅ shiftObj F (n + 1) :=
    ((shiftFunctorAdd' (DerivedCategory C) n 1 (n + 1) rfl).symm.app _)
  have step (n : ℤ) (h : ∀ F : C, Function.Bijective
      (totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) (shiftObj F n))) (F : C) :
      Function.Bijective
        (totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) ((shiftObj F n)⟦(1 : ℤ)⟧)) := by
    have hinj (F : C) : Function.Injective
        (totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) ((shiftObj F n)⟦(1 : ℤ)⟧)) := by
      obtain ⟨I, Q, i, p, w, hS, hI, hb⟩ := hres F
      obtain ⟨f, g, δ, hT⟩ := exists_triangle_shiftObj hS n
      have h2 (k : ℤ) := bijective_totalPairing_of_acyclic G₀ m d hV hI hb k
      have h3 := bijective_totalPairing_of_iso _ _ (e I n).symm (h2 (n + 1))
      exact injective_totalPairing_shift G₀.mapDerivedCategory (derivedCls G₀ m d)
        (Triangle.mk f g δ) hT (h2 n).2 (h Q).1 h3.1
    refine ⟨hinj F, ?_⟩
    obtain ⟨I, Q, i, p, w, hS, hI, hb⟩ := hres F
    obtain ⟨f, g, δ, hT⟩ := exists_triangle_shiftObj hS n
    have h2 (k : ℤ) := bijective_totalPairing_of_acyclic G₀ m d hV hI hb k
    have h3 := bijective_totalPairing_of_iso _ _ (e I n).symm (h2 (n + 1))
    exact surjective_totalPairing_shift G₀.mapDerivedCategory (derivedCls G₀ m d)
      (Triangle.mk f g δ) hT (h Q).2 h3.2 (hinj Q)
  have hnat (k : ℕ) : ∀ F : C, Function.Bijective
      (totalPairing G₀.mapDerivedCategory (derivedCls G₀ m d) (shiftObj F ((k : ℤ) - 1))) := by
    induction k with
    | zero => exact fun F => bijective_totalPairing_of_neg G₀ m d F (by simp)
    | succ k ih =>
      intro F
      have h1 := bijective_totalPairing_of_iso _ _ (e F ((k : ℤ) - 1)) (step _ ih F)
      have h2 : ((k : ℤ) - 1) + 1 = ((k + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rwa [h2] at h1
  rcases lt_or_ge n 0 with hn | hn
  · exact bijective_totalPairing_of_neg G₀ m d F hn
  · have h1 := hnat (n + 1).toNat F
    have h2 : (((n + 1).toNat : ℕ) : ℤ) - 1 = n := by omega
    rwa [h2] at h1

end MathlibExt.AlgebraicGeometry.BettiKunneth

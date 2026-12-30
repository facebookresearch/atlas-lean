/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FiveLemma
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# A five lemma for a sum of pairings

Let `G : C ⥤ D` be a linear functor, let `B i` be finitely many objects of `C` and `A` an object of
`D`, and let `m i` be linear maps from modules `V i` to the morphisms from `A` to `G.obj (B i)`. The
total pairing `totalPairing G m F` sends a family of tensors `v ⊗ t`, for `v` in `V i` and `t` a
morphism from `B i` to `F`, to the sum over `i` of the composites of `m i v` with `G.map t`.

If `G` is a triangulated functor and the modules `V i` are flat, both sides are exact on
distinguished triangles, and the five lemma gives injectivity and surjectivity at the shift of the
first object of a triangle from the behaviour at the other objects.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped TensorProduct

section TotalPairing

variable {R : Type*} [CommRing R] {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  [Preadditive D] [Linear R C] [Linear R D] (G : C ⥤ D) [G.Additive] [G.Linear R]
  {ι : Type*} [Fintype ι] {A : D} {B : ι → C} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module R (V i)] (m : ∀ i, V i →ₗ[R] (A ⟶ G.obj (B i)))

/-- For the index `i`, the linear map sending `v ⊗ t`, with `t : B i ⟶ F`, to `m i v ≫ G.map t`. -/
def homPairing (i : ι) (F : C) : V i ⊗[R] (B i ⟶ F) →ₗ[R] (A ⟶ G.obj F) :=
  TensorProduct.lift (LinearMap.mk₂ R (fun v t => m i v ≫ G.map t)
    (fun v v' t => by simp) (fun c v t => by simp) (fun v t t' => by simp [Functor.map_add])
    (fun c v t => by simp [Functor.map_smul]))

omit [Fintype ι] in
/-- The pairing for one index sends `v ⊗ t` to `m i v ≫ G.map t`. -/
theorem homPairing_tmul (i : ι) (F : C) (v : V i) (t : B i ⟶ F) :
    homPairing G m i F (v ⊗ₜ t) = m i v ≫ G.map t := rfl

/-- The sum over all indices `i` of the maps `homPairing G m i F`. -/
def totalPairing (F : C) : (∀ i, V i ⊗[R] (B i ⟶ F)) →ₗ[R] (A ⟶ G.obj F) :=
  ∑ i, homPairing G m i F ∘ₗ LinearMap.proj i

/-- The value of the total pairing is the sum of the values of the pairings for each index. -/
theorem totalPairing_apply (F : C) (α : ∀ i, V i ⊗[R] (B i ⟶ F)) :
    totalPairing G m F α = ∑ i, homPairing G m i F (α i) := by
  simp [totalPairing]

variable (R V B) in
/-- The source of the total pairing is functorial. -/
private def pairMap {F F' : C} (g : F ⟶ F') :
    (∀ i, V i ⊗[R] (B i ⟶ F)) →ₗ[R] (∀ i, V i ⊗[R] (B i ⟶ F')) :=
  LinearMap.pi fun i => (Linear.rightComp R (B i) g).lTensor (V i) ∘ₗ LinearMap.proj i

omit [Fintype ι] in
private theorem homPairing_naturality (i : ι) {F F' : C} (g : F ⟶ F') (α : V i ⊗[R] (B i ⟶ F)) :
    homPairing G m i F' ((Linear.rightComp R (B i) g).lTensor (V i) α) =
      homPairing G m i F α ≫ G.map g := by
  induction α with
  | tmul v t => simp [homPairing_tmul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, Preadditive.add_comp]

/-- The total pairing is natural. -/
private theorem totalPairing_naturality {F F' : C} (g : F ⟶ F') (α : ∀ i, V i ⊗[R] (B i ⟶ F)) :
    totalPairing G m F' (pairMap R B V g α) = totalPairing G m F α ≫ G.map g := by
  rw [totalPairing_apply, totalPairing_apply, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => homPairing_naturality G m i g (α i)

omit [Fintype ι] in
private theorem pairMap_comp {F F' F'' : C} (g : F ⟶ F') (g' : F' ⟶ F'') :
    pairMap R B V (g ≫ g') = pairMap R B V g' ∘ₗ pairMap R B V g := by
  refine LinearMap.ext fun α => funext fun i => ?_
  have h : Linear.rightComp R (B i) (g ≫ g') =
      Linear.rightComp R (B i) g' ∘ₗ Linear.rightComp R (B i) g := by
    ext t; simp
  change (Linear.rightComp R (B i) (g ≫ g')).lTensor (V i) (α i) = _
  rw [h, LinearMap.lTensor_comp]
  rfl

omit [Fintype ι] in
private theorem pairMap_id (F : C) : pairMap R B V (𝟙 F) = LinearMap.id := by
  refine LinearMap.ext fun α => funext fun i => ?_
  have h : Linear.rightComp R (B i) (𝟙 F) = LinearMap.id := by
    ext t; simp
  change (Linear.rightComp R (B i) (𝟙 F)).lTensor (V i) (α i) = _
  rw [h, LinearMap.lTensor_id]
  rfl

/-- Bijectivity of the total pairing only depends on the object `F` up to isomorphism. -/
theorem bijective_totalPairing_of_iso {F F' : C} (e : F ≅ F')
    (h : Function.Bijective (totalPairing G m F)) : Function.Bijective (totalPairing G m F') := by
  have h1 : Function.Bijective (pairMap R B V e.hom) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨pairMap R B V e.inv, fun α => ?_, fun α => ?_⟩
    · rw [← LinearMap.comp_apply, ← pairMap_comp, e.hom_inv_id, pairMap_id, LinearMap.id_apply]
    · rw [← LinearMap.comp_apply, ← pairMap_comp, e.inv_hom_id, pairMap_id, LinearMap.id_apply]
  have h2 : Function.Bijective (fun a : A ⟶ G.obj F => a ≫ G.map e.hom) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun a => a ≫ G.map e.inv, fun a => ?_,
      fun a => ?_⟩
    · simp [← Functor.map_comp]
    · simp [← Functor.map_comp]
  rw [← h1.of_comp_iff]
  exact (congrArg Function.Bijective (funext fun α => totalPairing_naturality G m e.hom α)).mpr
    (h2.comp h)

/-- Composition with the image of a morphism, as a linear map. -/
private def postMap (A : D) {F F' : C} (g : F ⟶ F') : (A ⟶ G.obj F) →ₗ[R] (A ⟶ G.obj F') :=
  Linear.rightComp R A (G.map g)

private theorem postMap_comp_totalPairing {F F' : C} (g : F ⟶ F') :
    postMap G A g ∘ₗ totalPairing G m F = totalPairing G m F' ∘ₗ pairMap R B V g :=
  LinearMap.ext fun α => (totalPairing_naturality G m g α).symm

section Triangles

variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [G.CommShift ℤ] [G.IsTriangulated]

omit [Fintype ι] in
/-- The source of the total pairing is exact on distinguished triangles. -/
private theorem exact_pairMap [∀ i, Module.Flat R (V i)] (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (pairMap R B V T.mor₁) (pairMap R B V T.mor₂) := by
  have h (i : ι) : Function.Exact ((Linear.rightComp R (B i) T.mor₁).lTensor (V i))
      ((Linear.rightComp R (B i) T.mor₂).lTensor (V i)) := by
    apply Module.Flat.lTensor_exact
    intro t
    constructor
    · intro ht
      obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ T hT t ht
      exact ⟨s, hs.symm⟩
    · rintro ⟨s, rfl⟩
      simp [comp_distTriang_mor_zero₁₂ T hT]
  intro α
  constructor
  · intro hα
    choose β hβ using fun i => (h i (α i)).mp (congrFun hα i)
    exact ⟨β, funext hβ⟩
  · rintro ⟨β, rfl⟩
    exact funext fun i => (h i).apply_apply_eq_zero (β i)

omit [Linear R C] [G.Linear R] [G.Additive] in
/-- The target of the total pairing is exact on distinguished triangles. -/
private theorem exact_postMap (A : D) (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (postMap (R := R) G A T.mor₁) (postMap (R := R) G A T.mor₂) := by
  intro t
  constructor
  · intro ht
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ _ (G.map_distinguished T hT) t ht
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, rfl⟩
    change (s ≫ G.map T.mor₁) ≫ G.map T.mor₂ = 0
    rw [Category.assoc, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT, G.map_zero, comp_zero]

omit [Fintype ι] in
private theorem exact_pairMap₁ [∀ i, Module.Flat R (V i)] (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (pairMap R B V T.mor₂) (pairMap R B V T.mor₃) :=
  exact_pairMap T.rotate (rot_of_distTriang _ hT)

omit [Fintype ι] in
private theorem exact_pairMap₂ [∀ i, Module.Flat R (V i)] (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (pairMap R B V T.mor₃) (pairMap R B V (-T.mor₁⟦(1 : ℤ)⟧')) :=
  exact_pairMap T.rotate.rotate (rot_of_distTriang _ (rot_of_distTriang _ hT))

omit [Fintype ι] in
private theorem exact_pairMap₃ [∀ i, Module.Flat R (V i)] (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (pairMap R B V (-T.mor₁⟦(1 : ℤ)⟧')) (pairMap R B V (-T.mor₂⟦(1 : ℤ)⟧')) :=
  exact_pairMap T.rotate.rotate.rotate
    (rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hT)))

omit [Linear R C] [G.Linear R] [G.Additive] in
private theorem exact_postMap₁ (A : D) (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (postMap (R := R) G A T.mor₂) (postMap (R := R) G A T.mor₃) :=
  exact_postMap G A T.rotate (rot_of_distTriang _ hT)

omit [Linear R C] [G.Linear R] [G.Additive] in
private theorem exact_postMap₂ (A : D) (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (postMap (R := R) G A T.mor₃) (postMap (R := R) G A (-T.mor₁⟦(1 : ℤ)⟧')) :=
  exact_postMap G A T.rotate.rotate (rot_of_distTriang _ (rot_of_distTriang _ hT))

omit [Linear R C] [G.Linear R] [G.Additive] in
private theorem exact_postMap₃ (A : D) (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (postMap (R := R) G A (-T.mor₁⟦(1 : ℤ)⟧'))
      (postMap (R := R) G A (-T.mor₂⟦(1 : ℤ)⟧')) :=
  exact_postMap G A T.rotate.rotate.rotate
    (rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hT)))

/-- Let `G` be a triangulated functor, `V i` flat modules and `T` a distinguished triangle. If the
total pairing is surjective at `T.obj₂`, and injective at `T.obj₃` and at the shift of `T.obj₂` by
one, then it is injective at the shift of `T.obj₁` by one. -/
theorem injective_totalPairing_shift [∀ i, Module.Flat R (V i)] (T : Triangle C)
    (hT : T ∈ distTriang C) (h₂ : Function.Surjective (totalPairing G m T.obj₂))
    (h₃ : Function.Injective (totalPairing G m T.obj₃))
    (h₂' : Function.Injective (totalPairing G m (T.obj₂⟦(1 : ℤ)⟧))) :
    Function.Injective (totalPairing G m (T.obj₁⟦(1 : ℤ)⟧)) := by
  have c₁ := postMap_comp_totalPairing G m T.mor₂
  have c₂ := postMap_comp_totalPairing G m T.mor₃
  have c₃ := postMap_comp_totalPairing G m (-T.mor₁⟦(1 : ℤ)⟧')
  have e₁ := exact_pairMap₁ (R := R) (B := B) (V := V) T hT
  have e₂ := exact_pairMap₂ (R := R) (B := B) (V := V) T hT
  have e₃ := exact_postMap₁ (R := R) G A T hT
  exact LinearMap.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _
    c₁ c₂ c₃ e₁ e₂ e₃ h₂ h₃ h₂'

/-- Let `G` be a triangulated functor, `V i` flat modules and `T` a distinguished triangle. If the
total pairing is surjective at `T.obj₃` and at the shift of `T.obj₂` by one, and injective at the
shift of `T.obj₃` by one, then it is surjective at the shift of `T.obj₁` by one. -/
theorem surjective_totalPairing_shift [∀ i, Module.Flat R (V i)] (T : Triangle C)
    (hT : T ∈ distTriang C) (h₃ : Function.Surjective (totalPairing G m T.obj₃))
    (h₂' : Function.Surjective (totalPairing G m (T.obj₂⟦(1 : ℤ)⟧)))
    (h₃' : Function.Injective (totalPairing G m (T.obj₃⟦(1 : ℤ)⟧))) :
    Function.Surjective (totalPairing G m (T.obj₁⟦(1 : ℤ)⟧)) := by
  have c₁ := postMap_comp_totalPairing G m T.mor₃
  have c₂ := postMap_comp_totalPairing G m (-T.mor₁⟦(1 : ℤ)⟧')
  have c₃ := postMap_comp_totalPairing G m (-T.mor₂⟦(1 : ℤ)⟧')
  have e₁ := exact_pairMap₃ (R := R) (B := B) (V := V) T hT
  have e₂ := exact_postMap₂ (R := R) G A T hT
  have e₃ := exact_postMap₃ (R := R) G A T hT
  exact LinearMap.surjective_of_surjective_of_surjective_of_injective _ _ _ _ _ _ _ _ _ _
    c₁ c₂ c₃ e₁ e₂ e₃ h₃ h₂' h₃'

end Triangles

end TotalPairing

end MathlibExt.AlgebraicGeometry.BettiKunneth

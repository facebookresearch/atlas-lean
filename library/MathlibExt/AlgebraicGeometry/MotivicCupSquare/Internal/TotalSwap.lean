/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TotalComplexSymmetryDownNat
public import MathlibExt.AlgebraicGeometry.MotivicTensorOperations
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.BifunctorShift

/-!
# The exchange of the two variables on total complexes

Let `C` be a category with zero morphisms, let `D` be a preadditive category, and let `T` be a
bifunctor from `C` to `D`, that is a functor `C ⥤ C ⥤ D`, which preserves zero morphisms in both
variables. Let `β : T(X, Y) ⟶ T(Y, X)` be natural in both variables. Take a total complex shape with
a symmetry, and complexes `K` and `L` in `C` for which the total complexes of `T(K, L)` and of
`T(L, K)` exist. Then `β` gives a map from the first total complex to the second one, with the signs
of the symmetry: for complexes indexed by the integers, these are the Koszul signs.

If `C` is preadditive and `T` is additive in both variables, then for cochain complexes indexed by
the integers this map commutes with the shift of both variables by `a`, up to the sign
`(-1) ^ (a * a)`. For a tensor product of Nisnevich sheaves which is additive in both variables, it
is compatible with the extension by zero of complexes indexed by the natural numbers to complexes
indexed by the integers.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [Preadditive D]
  {I J : Type*} {c : ComplexShape I} (c' : ComplexShape J) [DecidableEq J]
  [TotalComplexShape c c c'] [TotalComplexShapeSymmetry c c c']
  {T : C ⥤ C ⥤ D} [T.PreservesZeroMorphisms] [∀ X, (T.obj X).PreservesZeroMorphisms]
  (β : T ⟶ T.flip)

/- Let `T` be a bifunctor which preserves zero morphisms in both variables. The map of bicomplexes
`T(K, L) ⟶ T.flip(K, L)` given in each bidegree by a natural transformation `β : T ⟶ T.flip`. -/
private def bicomplexSwap (K L : HomologicalComplex C c) :
    ((T.mapBifunctorHomologicalComplex c c).obj K).obj L ⟶
      ((T.flip.mapBifunctorHomologicalComplex c c).obj K).obj L where
  f i :=
    { f := fun j => (β.app (K.X i)).app (L.X j)
      comm' := fun j j' _ => ((β.app (K.X i)).naturality (L.d j j')).symm }
  comm' i i' _ := by
    ext j
    exact (NatTrans.congr_app (β.naturality (K.d i i')) (L.X j)).symm

end HomologicalComplex

/-! ## The exchange of the two variables -/

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open HomologicalComplex

section Bifunctor

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [Preadditive D]
  {I J : Type*} {c : ComplexShape I} (c' : ComplexShape J) [DecidableEq J]
  [TotalComplexShape c c c'] [TotalComplexShapeSymmetry c c c']
  {T : C ⥤ C ⥤ D} [T.PreservesZeroMorphisms] [∀ X, (T.obj X).PreservesZeroMorphisms]
  (β : T ⟶ T.flip)
  (K L : HomologicalComplex C c) [HasMapBifunctor K L T c'] [HasMapBifunctor L K T c']

/-- Let `T` be a bifunctor which preserves zero morphisms in both variables, and let `K` and `L` be
complexes for which the total complexes of `T(K, L)` and of `T(L, K)` exist. The exchange of
variables `Tot T(K, L) ⟶ Tot T(L, K)` given by a natural transformation `β : T ⟶ T.flip`, with the
signs of the symmetry of the total complex shape. -/
public def totalSwap : mapBifunctor K L T c' ⟶ mapBifunctor L K T c' :=
  HomologicalComplex₂.total.map (bicomplexSwap β K L) c' ≫ (mapBifunctorFlipIso L K T c').hom

-- On the summand `T(Kᵢ, Lⱼ)`, the exchange of variables is `β` multiplied by the sign `σ(j, i)` of
-- the complex shapes.
public theorem ι_totalSwap (i j : I) (n : J) (h : ComplexShape.π c c c' (i, j) = n)
    (h' : ComplexShape.π c c c' (j, i) = n) :
    ιMapBifunctor K L T c' i j n h ≫ (totalSwap c' β K L).f n =
      ComplexShape.σ c c c' j i • (β.app (K.X i)).app (L.X j) ≫
        ιMapBifunctor L K T c' j i n h' := by
  have h₁ : ιMapBifunctor K L T c' i j n h ≫
      (HomologicalComplex₂.total.map (bicomplexSwap β K L) c').f n =
        (β.app (K.X i)).app (L.X j) ≫ ιMapBifunctor K L T.flip c' i j n h :=
    HomologicalComplex₂.ιTotal_map _ _ _ _ _ _ _ _
  have h₂ := ι_mapBifunctorFlipIso_hom L K T c' j i n h
  rw [totalSwap, comp_f, reassoc_of% h₁, h₂, Linear.comp_units_smul]

end Bifunctor

private theorem flip_naturality {C D : Type*} [Category* C] [Category* D] {T : C ⥤ C ⥤ D}
    (β : T ⟶ T.flip) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (T.map f).app Y ≫ (T.obj X').map g ≫ (β.app X').app Y' =
      (β.app X).app Y ≫ (T.map g).app X ≫ (T.obj Y').map f := by
  have h₁ : (T.map f).app Y ≫ (β.app X').app Y = (β.app X).app Y ≫ (T.obj Y).map f :=
    NatTrans.congr_app (β.naturality f) Y
  have h₂ : (T.obj X').map g ≫ (β.app X').app Y' = (β.app X').app Y ≫ (T.map g).app X' :=
    (β.app X').naturality g
  rw [h₂, reassoc_of% h₁, (T.map g).naturality f]

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

/-! ## Shifts of both variables -/

namespace CochainComplex

open HomologicalComplex MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

-- In this section `T` is a bifunctor which is additive in both variables, and the total complexes
-- which occur are supposed to exist.
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {T : C ⥤ C ⥤ D} [T.Additive] [∀ X, (T.obj X).Additive] (β : T ⟶ T.flip)

/- For cochain complexes `K` and `L` indexed by `ℤ`, the isomorphism
`Tot T(K⟦a⟧, L⟦b⟧) ≅ (Tot T(K, L))⟦a + b⟧` obtained by moving first the shift of the first complex
and then that of the second one. -/
private def mapBifunctorShift₁₂Iso (K L : CochainComplex C ℤ) [HasMapBifunctor K L T] (a b : ℤ) :
    mapBifunctor (K⟦a⟧) (L⟦b⟧) T ≅ (mapBifunctor K L T)⟦a + b⟧ :=
  mapBifunctorShift₁Iso K (L⟦b⟧) T a ≪≫
    (CategoryTheory.shiftFunctor _ a).mapIso (mapBifunctorShift₂Iso K L T b) ≪≫
    ((CategoryTheory.shiftFunctorAdd' _ b a (a + b) (by omega)).app (mapBifunctor K L T)).symm

/- The formula for `mapBifunctorShift₁₂Iso` on a summand. -/
private lemma ι_mapBifunctorShift₁₂Iso_hom_f (K L : CochainComplex C ℤ) [HasMapBifunctor K L T]
    (a b i j n i' j' n' : ℤ) (h : i + j = n) (hi : i' = i + a) (hj : j' = j + b)
    (hn : n' = n + (a + b)) :
    ιMapBifunctor (K⟦a⟧) (L⟦b⟧) T i j n h ≫ (mapBifunctorShift₁₂Iso (T := T) K L a b).hom.f n =
      (i' * b).negOnePow •
        ((T.map (shiftFunctorObjXIso K a i i' hi).hom).app ((L⟦b⟧).X j) ≫
          (T.obj (K.X i')).map (shiftFunctorObjXIso L b j j' hj).hom ≫
            ιMapBifunctor K L T i' j' n' (by omega) ≫
              (shiftFunctorObjXIso (mapBifunctor K L T) (a + b) n n' hn).inv) := by
  subst hi hj h
  obtain rfl : n' = i + j + a + b := by omega
  simp only [mapBifunctorShift₁₂Iso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
    comp_f]
  rw [ι_mapBifunctorShift₁Iso_hom_f_assoc K (L⟦b⟧) T a i j (i + j) rfl (i + a) (i + j + a)
    rfl rfl]
  have h₂ := ι_mapBifunctorShift₂Iso_hom_f K L T b (i + a) j (i + j + a) (by omega)
    (j + b) (i + j + a + b) rfl rfl
  have h₃ : (shiftFunctorObjXIso (mapBifunctor K (L⟦b⟧) T) a (i + j) (i + j + a) rfl).inv ≫
      ((mapBifunctorShift₂Iso K L T b).hom⟦a⟧').f (i + j) =
        (mapBifunctorShift₂Iso K L T b).hom.f (i + j + a) := by
    simp [shiftFunctorObjXIso, XIsoOfEq]
  rw [reassoc_of% h₃, reassoc_of% h₂]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  congr 3
  simp [shiftFunctorObjXIso, XIsoOfEq, shiftFunctorAdd'_inv_app_f']

/- Let `K` and `L` be cochain complexes indexed by `ℤ`. Under the isomorphisms
`Tot T(K⟦a⟧, L⟦a⟧) ≅ (Tot T(K, L))⟦a + a⟧`, the signed swap of `K⟦a⟧` and `L⟦a⟧` corresponds to
`(-1) ^ (a * a)` times the shift of the signed swap of `K` and `L`. -/
private lemma totalSwap_mapBifunctorShift₁₂Iso_hom (K L : CochainComplex C ℤ)
    [HasMapBifunctor K L T]
    [HasMapBifunctor L K T] (a : ℤ) :
    totalSwap (.up ℤ) β (K⟦a⟧) (L⟦a⟧) ≫ (mapBifunctorShift₁₂Iso (T := T) L K a a).hom =
      (a * a).negOnePow • ((mapBifunctorShift₁₂Iso (T := T) K L a a).hom ≫
        (totalSwap (.up ℤ) β K L)⟦a + a⟧') := by
  ext n i j h
  dsimp at h
  have h' : j + i = n := by omega
  have e₁ := ι_mapBifunctorShift₁₂Iso_hom_f (T := T) K L a a i j n (i + a) (j + a) (n + (a + a))
    h rfl rfl rfl
  have e₂ := ι_mapBifunctorShift₁₂Iso_hom_f (T := T) L K a a j i n (j + a) (i + a) (n + (a + a))
    h' rfl rfl rfl
  have e₃ := ι_totalSwap (.up ℤ) β K L (i + a) (j + a) (n + (a + a)) (by dsimp; omega)
    (by dsimp; omega)
  have e₄ : (shiftFunctorObjXIso (mapBifunctor K L T) (a + a) n (n + (a + a)) rfl).inv ≫
      ((totalSwap (.up ℤ) β K L)⟦a + a⟧').f n =
        (totalSwap (.up ℤ) β K L).f (n + (a + a)) ≫
          (shiftFunctorObjXIso (mapBifunctor L K T) (a + a) n (n + (a + a)) rfl).inv := by
    simp [shiftFunctorObjXIso, XIsoOfEq]
  have hf : (T.map (shiftFunctorObjXIso K a i (i + a) rfl).hom).app ((L⟦a⟧).X j) ≫
      (β.app (K.X (i + a))).app ((L⟦a⟧).X j) =
      (β.app ((K⟦a⟧).X i)).app ((L⟦a⟧).X j) ≫
        (T.obj ((L⟦a⟧).X j)).map (shiftFunctorObjXIso K a i (i + a) rfl).hom :=
    NatTrans.congr_app (β.naturality (shiftFunctorObjXIso K a i (i + a) rfl).hom) ((L⟦a⟧).X j)
  have hg : (T.obj (K.X (i + a))).map (shiftFunctorObjXIso L a j (j + a) rfl).hom ≫
      (β.app (K.X (i + a))).app (L.X (j + a)) =
      (β.app (K.X (i + a))).app ((L⟦a⟧).X j) ≫
        (T.map (shiftFunctorObjXIso L a j (j + a) rfl).hom).app (K.X (i + a)) :=
    (β.app (K.X (i + a))).naturality (shiftFunctorObjXIso L a j (j + a) rfl).hom
  have hn : (T.obj ((L⟦a⟧).X j)).map (shiftFunctorObjXIso K a i (i + a) rfl).hom ≫
      (T.map (shiftFunctorObjXIso L a j (j + a) rfl).hom).app (K.X (i + a)) =
      (T.map (shiftFunctorObjXIso L a j (j + a) rfl).hom).app ((K⟦a⟧).X i) ≫
        (T.obj (L.X (j + a))).map (shiftFunctorObjXIso K a i (i + a) rfl).hom :=
    (T.map (shiftFunctorObjXIso L a j (j + a) rfl).hom).naturality _
  rw [comp_f, reassoc_of% ι_totalSwap (.up ℤ) β (K⟦a⟧) (L⟦a⟧) i j n h h', units_smul_f_apply,
    comp_f, Linear.comp_units_smul, reassoc_of% e₁]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, e₂, e₄,
    reassoc_of% e₃, smul_smul]
  rw [reassoc_of% hg, reassoc_of% hf, reassoc_of% hn]
  congr 1
  have hσ (p q : ℤ) : ComplexShape.σ (.up ℤ) (.up ℤ) (.up ℤ) p q = (p * q).negOnePow := rfl
  simp only [hσ, ← Int.negOnePow_add]
  rw [Int.negOnePow_eq_iff]
  simp only [Int.even_sub, Int.even_add, Int.even_mul]
  tauto

/- The previous identity for `K = L`, stated for complexes `X` and `Y`, endomorphisms `w` and `v`
and an isomorphism `e` which are equal to those of this identity. -/
private lemma comp_hom_eq_of_heq (K : CochainComplex C ℤ) (a : ℤ)
    [∀ K L : CochainComplex C ℤ, HomologicalComplex.HasMapBifunctor K L T (.up ℤ)]
    {X Y : CochainComplex D ℤ}
    (hX : X = HomologicalComplex.mapBifunctor (K⟦a⟧) (K⟦a⟧) T (.up ℤ))
    (hY : Y = HomologicalComplex.mapBifunctor K K T (.up ℤ))
    {w : X ⟶ X} (hw : HEq w (totalSwap (.up ℤ) β (K⟦a⟧) (K⟦a⟧)))
    {v : Y ⟶ Y} (hv : HEq v (totalSwap (.up ℤ) β K K)) {e : X ≅ Y⟦a + a⟧}
    (he : HEq e (mapBifunctorShift₁₂Iso (T := T) K K a a)) :
    w ≫ e.hom = (a * a).negOnePow • (e.hom ≫ v⟦a + a⟧') := by
  subst hX hY
  obtain rfl := eq_of_heq hw
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq he
  exact totalSwap_mapBifunctorShift₁₂Iso_hom (T := T) β K K a

end CochainComplex

/-! ## Complexes of Nisnevich sheaves -/

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicCycleProducts MotivicTensorOperations

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]

/-- The exchange of the two factors of the degreewise tensor product of two simplicial sheaves,
given in each degree by an exchange `τ` of the factors of tensor products of sheaves. -/
@[expose] public def simplicialSwap {N : NisTensorSystem k} (τ : N.functor ⟶ N.functor.flip)
    (F H : SimplicialObject (NisModules (k := k))) :
    simplicialTensor N F H ⟶ simplicialTensor N H F where
  app n := (τ.app (F.obj n)).app (H.obj n)
  naturality _ _ a := by
    exact (Category.assoc _ _ _).trans (flip_naturality τ (F.map a) (H.map a))

-- In what follows the tensor product of Nisnevich sheaves is supposed additive in both variables.
variable (N : NisTensorSystem k) [N.functor.Additive] [∀ F, (N.functor.obj F).Additive]
  (τ : N.functor ⟶ N.functor.flip)

private theorem tensorShiftIso_heq (K : CochainComplex (NisModules (k := k)) ℤ) (a : ℤ) :
    HEq (tensorShiftIso N K K a a)
      (CochainComplex.mapBifunctorShift₁₂Iso (T := N.functor) K K a a) := HEq.rfl

-- For `K⟦a⟧ ⊗ K⟦a⟧ ≅ (K ⊗ K)⟦a + a⟧`, the exchanges agree up to the sign `(-1) ^ (a * a)`.
public theorem totalSwap_tensorShiftIso (K : CochainComplex (NisModules (k := k)) ℤ) (a : ℤ) :
    totalSwap (ComplexShape.up ℤ) τ (K⟦a⟧) (K⟦a⟧) ≫ (tensorShiftIso N K K a a).hom =
      (a * a).negOnePow •
        ((tensorShiftIso N K K a a).hom ≫ (totalSwap (ComplexShape.up ℤ) τ K K)⟦a + a⟧') :=
  CochainComplex.comp_hom_eq_of_heq (T := N.functor) τ K a rfl rfl HEq.rfl HEq.rfl
    (tensorShiftIso_heq N K a)

/- The normalization of the comparison between the tensor product of two extensions and the
extension of the tensor product, on the summand `(a, b)` in degree `n = a + b`. -/
private theorem negativeTensor_summand (V : NegativeTensorComparison N)
    (K L : ChainComplex (NisModules (k := k)) ℕ) (a b n : ℕ) (h : a + b = n) :
    HomologicalComplex.ιMapBifunctor (K.extend negativeEmbedding) (L.extend negativeEmbedding)
        N.functor (ComplexShape.up ℤ) (-(a : ℤ)) (-(b : ℤ)) (-(n : ℤ)) (by dsimp; omega) ≫
      (V.iso K L).hom.f (-(n : ℤ)) ≫
        ((HomologicalComplex.mapBifunctor K L N.functor (ComplexShape.down ℕ)).extendXIso
          negativeEmbedding (i := n) (zero_sub _)).hom =
    ((N.functor.map (K.extendXIso negativeEmbedding (i := a) (zero_sub _)).hom).app
        ((L.extend negativeEmbedding).X (-(b : ℤ))) ≫
      (N.functor.obj (K.X a)).map (L.extendXIso negativeEmbedding (i := b) (zero_sub _)).hom) ≫
        HomologicalComplex.ιMapBifunctor K L N.functor (ComplexShape.down ℕ) a b n h := by
  subst h
  exact V.summand K L a b

-- Extending complexes by zero to all integers is compatible with the exchange of factors.
public theorem totalSwap_negativeTensor (V : NegativeTensorComparison N)
    (K L : ChainComplex (NisModules (k := k)) ℕ) :
    totalSwap (ComplexShape.up ℤ) τ (K.extend negativeEmbedding) (L.extend negativeEmbedding) ≫
        (V.iso L K).hom =
      (V.iso K L).hom ≫ (negativeEmbedding.extendFunctor (NisModules (k := k))).map
        (totalSwap (ComplexShape.down ℕ) τ K L) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  dsimp at h
  by_cases hi : ∃ a, negativeEmbedding.f a = i
  swap
  · apply IsZero.eq_of_src
    exact ((N.functor.flip.obj ((L.extend negativeEmbedding).X j)).map_isZero
      (K.isZero_extend_X negativeEmbedding i (not_exists.1 hi)))
  by_cases hj : ∃ b, negativeEmbedding.f b = j
  swap
  · apply IsZero.eq_of_src
    exact ((N.functor.obj ((K.extend negativeEmbedding).X i)).map_isZero
      (L.isZero_extend_X negativeEmbedding j (not_exists.1 hj)))
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  obtain rfl : i = -(a : ℤ) := by rw [← ha]; exact zero_sub _
  obtain rfl : j = -(b : ℤ) := by rw [← hb]; exact zero_sub _
  obtain rfl : n = -((a + b : ℕ) : ℤ) := by rw [← h]; push_cast; ring
  have e₁ := negativeTensor_summand N V K L a b (a + b) rfl
  have e₂ := negativeTensor_summand N V L K b a (a + b) (Nat.add_comm b a)
  have e₃ := ι_totalSwap (ComplexShape.up ℤ) τ
    (K.extend negativeEmbedding) (L.extend negativeEmbedding) (-(a : ℤ)) (-(b : ℤ))
    (-((a + b : ℕ) : ℤ)) h (by dsimp; omega)
  have e₄ := ι_totalSwap (ComplexShape.down ℕ) τ K L a b (a + b) rfl
    (Nat.add_comm b a)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reassoc_of% e₃,
    ← cancel_mono ((HomologicalComplex.mapBifunctor L K N.functor
      (ComplexShape.down ℕ)).extendXIso negativeEmbedding (i := a + b) (zero_sub _)).hom]
  have e₅ : ((negativeEmbedding.extendFunctor (NisModules (k := k))).map
      (totalSwap (ComplexShape.down ℕ) τ K L)).f
        (-((a + b : ℕ) : ℤ)) ≫ ((HomologicalComplex.mapBifunctor L K N.functor
          (ComplexShape.down ℕ)).extendXIso negativeEmbedding (i := a + b) (zero_sub _)).hom =
      ((HomologicalComplex.mapBifunctor K L N.functor (ComplexShape.down ℕ)).extendXIso
        negativeEmbedding (i := a + b) (zero_sub _)).hom ≫
          (totalSwap (ComplexShape.down ℕ) τ K L).f (a + b) := by
    refine (congrArg (· ≫ _) (HomologicalComplex.extendMap_f _ negativeEmbedding
      (i := a + b) (zero_sub _))).trans ?_
    simp
  simp only [Category.assoc, Linear.units_smul_comp, e₂, e₅, reassoc_of% e₁, e₄,
    Linear.comp_units_smul]
  rw [reassoc_of% flip_naturality τ (K.extendXIso negativeEmbedding (i := a) (zero_sub _)).hom
    (L.extendXIso negativeEmbedding (i := b) (zero_sub _)).hom]
  congr 1
  have hσ₁ : ComplexShape.σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (-(b : ℤ)) (-(a : ℤ)) = (-(b : ℤ) * -(a : ℤ)).negOnePow := rfl
  have hσ₂ : ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) b a =
      (-1 : ℤˣ) ^ (b * a) := rfl
  rw [hσ₁, hσ₂, neg_mul_neg, ← Nat.cast_mul]
  rfl

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

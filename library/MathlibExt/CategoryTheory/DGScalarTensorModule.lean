/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBarDiagonalModels
import MathlibExt.Algebra.Homology.TensorCochainCoherence

/-!
# Scalar tensor products of right DG modules

For a cochain complex `K` and a right DG module `M`, the value at `x` is `K ⊗ M(x)`.
A homogeneous arrow of degree `p` acts on the second factor with sign `(-1)^(p * i)`
when the first factor has degree `i`.
-/

open CategoryTheory MonoidalCategory
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels

universe u

noncomputable section

variable {k : Type u} [CommRing k] (K : Cochains k) {X Y Z : Cochains k}

private def tensorLeftCochain (p : ℤ) : Cochain X Y p →ₗ[k] Cochain (K ⊗ X) (K ⊗ Y) p where
  toFun f := Cochain.mk fun r s h => ((Cochain.ofHom (𝟙 K)).tensor f).v r s (by omega)
  map_add' f g := by
    refine Cochain.ext _ _ fun r s h => ?_
    simp only [Cochain.mk_v, Cochain.tensor_add_right, Cochain.add_v]
  map_smul' a f := by
    refine Cochain.ext _ _ fun r s h => ?_
    simp only [Cochain.mk_v, Cochain.tensor_v, RingHom.id_apply, Cochain.smul_v]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    simp only [HomologicalComplex.ι_mapBifunctorDesc, tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_comm a]

private theorem tensorLeftCochain_v {p : ℤ} (f : Cochain X Y p) (r s : ℤ) (h : r + p = s) :
    (tensorLeftCochain K p f).v r s h = ((Cochain.ofHom (𝟙 K)).tensor f).v r s (by omega) :=
  rfl

private theorem tensorLeftCochain_δ {p : ℤ} (f : Cochain X Y p) :
    tensorLeftCochain K (p + 1) (δ p (p + 1) f) = δ p (p + 1) (tensorLeftCochain K p f) := by
  refine Cochain.ext _ _ fun r s h => ?_
  have ht := Cochain.tensor_δ_v (Cochain.ofHom (𝟙 K)) f r s (by omega)
  rw [δ_ofHom, Cochain.tensor_zero_left, Cochain.zero_v, zero_add (_ : _ ⟶ _),
    Int.negOnePow_zero, one_smul, δ_v _ _ rfl _ _ _ _ _ _ rfl rfl] at ht
  rw [δ_v _ _ rfl _ _ _ _ _ _ rfl rfl, tensorLeftCochain_v, tensorLeftCochain_v,
    tensorLeftCochain_v]
  simpa only [zero_add] using! ht.symm

private theorem tensorLeftCochain_comp {p q n : ℤ} (f : Cochain X Y p) (g : Cochain Y Z q)
    (h : p + q = n) :
    tensorLeftCochain K n (f.comp g h) =
      (tensorLeftCochain K p f).comp (tensorLeftCochain K q g) h := by
  subst n
  refine Cochain.ext _ _ fun r s hrs => ?_
  have ht := Cochain.tensor_comp_tensor (Cochain.ofHom (𝟙 K)) (Cochain.ofHom (𝟙 K)) f g
  rw [mul_zero, Int.negOnePow_zero, one_smul, Cochain.comp_id] at ht
  have hv := congrArg (fun z => z.v r s (by omega)) ht
  rw [Cochain.comp_v _ _ _ r (r + p) s (by omega) (by omega)] at hv
  rw [Cochain.comp_v _ _ _ r (r + p) s rfl (by omega)]
  exact hv.symm

private def tensorLeftDGFunctor : EnrichedFunctor (Cochains k) (Cochains k) (Cochains k) := by
  refine EnrichedFunctor.ofDGMap (fun X => K ⊗ X) (fun p => tensorLeftCochain K p) ?_ ?_ ?_
  · intro X Y p f
    rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
    exact tensorLeftCochain_δ K f
  · intro X
    rw [dgId_linearHomComplex, dgId_linearHomComplex]
    exact Cochain.tensor_ofHom_id_id K X
  · intro X Y Z p q n f g h
    rw [dgComp_linearHomComplex, dgComp_linearHomComplex, Units.smul_def, map_zsmul,
      tensorLeftCochain_comp, Units.smul_def]

private theorem tensorLeftCochain_apply {p i j r s : ℤ} (f : Cochain X Y p) (h : i + j = r)
    (hs : r + p = s) (m : K.X i) (v : X.X j) :
    ((tensorLeftCochain K p f).v r s hs) (tensorElement K X h m v) =
      (p * i).negOnePow • tensorElement K Y (i := i) (j := j + p) (r := s) (by omega)
        m (f.v j (j + p) rfl v) := by
  have he : HomologicalComplex.ιTensorObj K X i j r h ≫ (tensorLeftCochain K p f).v r s hs =
      (p * i).negOnePow • ((𝟙 (K.X i) ⊗ₘ f.v j (j + p) rfl) ≫
        HomologicalComplex.ιTensorObj K Y i (j + p) s (by omega)) := by
    rw [tensorLeftCochain_v, Cochain.tensor_v, HomologicalComplex.ι_mapBifunctorDesc]
    suffices ∀ (b : ℤ) (hb : i + 0 = b), (p * i).negOnePow •
        (((Cochain.ofHom (𝟙 K)).v i b hb ⊗ₘ f.v j (j + p) rfl) ≫
          HomologicalComplex.ιTensorObj K Y b (j + p) s (by omega)) = _ from this _ rfl
    intro b hb
    obtain rfl : i = b := by omega
    rw [Cochain.ofHom_v, HomologicalComplex.id_f]
  change (HomologicalComplex.ιTensorObj K X i j r h ≫ (tensorLeftCochain K p f).v r s hs)
    (TensorProduct.tmul k m v) = _
  rw [he]
  change (p * i).negOnePow • ((𝟙 (K.X i) ⊗ₘ f.v j (j + p) rfl) ≫
    HomologicalComplex.ιTensorObj K Y i (j + p) s (by omega)) (TensorProduct.tmul k m v) = _
  rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply]
  rfl

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- Scalar DG tensors retain the native pointwise values and every signed homogeneous action. -/
@[nolint defsWithUnderscore]
public def scalar_tensor_dg_module (k : Type u) [Field k] (C : DGCat k)
    (K : Cochains k) (M : RightModule k C) : ScalarTensorModuleModel K M where
  module := ⟨M.toEnrichedFunctor.comp (Cochains k) (tensorLeftDGFunctor K)⟩
  valueIso _ := Iso.refl _
  action x y p i j r s h hs a m v := by
    have hmap : (tensorLeftDGFunctor K).dgMap p (M.toEnrichedFunctor.dgMap p a) =
        tensorLeftCochain K p (M.toEnrichedFunctor.dgMap p a) := by
      unfold tensorLeftDGFunctor
      generalize_proofs
      apply EnrichedFunctor.dgMap_ofDGMap <;> assumption
    rw [EnrichedFunctor.comp_dgMap, hmap]
    exact tensorLeftCochain_apply K (M.toEnrichedFunctor.dgMap p a) h hs m v

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

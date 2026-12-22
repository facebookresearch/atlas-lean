/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRowModelMaps
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Additive coefficient transport of split-cycle-row models

An additive functor maps the two split rows, their homology projection and section, and their
homotopy equivalence. Identity-component comparisons identify the mapped zero-differential
models with the models of the mapped graded objects. Natural coefficient transformations give
componentwise model maps compatible with chain-map readouts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}
  {K L : HomologicalComplex C c} {eK eL : ι ≃ ι}
  (R : SplitCycleRows K eK) (S : SplitCycleRows L eL)
  (F : C ⥤ D) [F.Additive]

/-- An additive functor maps the objects, maps and splittings of split-cycle rows.

Source: derived here. -/
def mapCoefficient : SplitCycleRows ((F.mapHomologicalComplex c).obj K) eK where
  B i := F.obj (R.B i)
  Z i := F.obj (R.Z i)
  H i := F.obj (R.H i)
  b i := F.map (R.b i)
  p i := F.map (R.p i)
  z i := F.map (R.z i)
  d i := F.map (R.d i)
  bp i := by rw [← F.map_comp, R.bp, F.map_zero]
  zd i := by rw [← F.map_comp, R.zd, F.map_zero]
  splitting₁ i := (R.splitting₁ i).map F
  splitting₂ i := (R.splitting₂ i).map F
  differential_eq i := by
    change F.map (K.d i (eK i)) =
      F.map (R.d i) ≫ F.map (R.b (eK i)) ≫ F.map (R.z (eK i))
    rw [R.differential_eq]
    simp only [Functor.map_comp]
  rel_iff := R.rel_iff

/-- An additive functor takes the canonical zero-differential model to the model of the mapped
graded objects by identity components.

Source: derived here. -/
def zeroModelCoefficientIso (H : ι → C) :
    (F.mapHomologicalComplex c).obj (((zeroDifferentialFunctor c).obj H)) ≅
      ((zeroDifferentialFunctor c).obj (fun i => F.obj (H i))) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl (F.obj (H i))) (by
    intro i j hij
    change 𝟙 (F.obj (H i)) ≫ 0 = F.map (0 : H i ⟶ H j) ≫ 𝟙 (F.obj (H j))
    simp only [Functor.map_zero, comp_zero, zero_comp])

/-- The forward coefficient comparison has identity degree components.

Source: derived here. -/
lemma zeroModelCoefficientIso_hom_f (H : ι → C) (i : ι) :
    (zeroModelCoefficientIso (c := c) F H).hom.f i = 𝟙 (F.obj (H i)) := rfl

/-- The inverse coefficient comparison has identity degree components.

Source: derived here. -/
lemma zeroModelCoefficientIso_inv_f (H : ι → C) (i : ι) :
    (zeroModelCoefficientIso (c := c) F H).inv.f i = 𝟙 (F.obj (H i)) := rfl

/-- Coefficient mapping carries the homology projection through the coefficient-model comparison.

Source: derived here. -/
lemma mapCoefficient_homologyProjection :
    (R.mapCoefficient F).homologyProjection =
      (F.mapHomologicalComplex c).map R.homologyProjection ≫
        (zeroModelCoefficientIso (c := c) F R.H).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map ((R.splitting₂ i).r) ≫ F.map (R.p i) =
    F.map ((R.splitting₂ i).r ≫ R.p i) ≫ 𝟙 (F.obj (R.H i))
  simp only [Functor.map_comp, Category.comp_id]

/-- Coefficient mapping carries the homology section through the inverse coefficient-model
comparison.

Source: derived here. -/
lemma mapCoefficient_homologySection :
    (R.mapCoefficient F).homologySection =
      (zeroModelCoefficientIso (c := c) F R.H).inv ≫
        (F.mapHomologicalComplex c).map R.homologySection := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map ((R.splitting₁ i).s) ≫ F.map (R.z i) =
    𝟙 (F.obj (R.H i)) ≫ F.map ((R.splitting₁ i).s ≫ R.z i)
  simp only [Functor.map_comp, Category.id_comp]

/-- Coefficient mapping carries a model map through the two coefficient-model comparisons.

Source: derived here. -/
lemma mapCoefficient_modelMap (f : K ⟶ L) :
    (R.mapCoefficient F).modelMap (S.mapCoefficient F)
        ((F.mapHomologicalComplex c).map f) =
      (zeroModelCoefficientIso (c := c) F R.H).inv ≫
        (F.mapHomologicalComplex c).map (R.modelMap S f) ≫
          (zeroModelCoefficientIso (c := c) F S.H).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  change ((F.map ((R.splitting₁ i).s) ≫ F.map (R.z i)) ≫ F.map (f.f i)) ≫
      (F.map ((S.splitting₂ i).r) ≫ F.map (S.p i)) =
    𝟙 (F.obj (R.H i)) ≫
      F.map ((((R.splitting₁ i).s ≫ R.z i) ≫ f.f i) ≫
        ((S.splitting₂ i).r ≫ S.p i)) ≫ 𝟙 (F.obj (S.H i))
  simp only [Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id]

/-- The mapped model-map component is the functor image of the model-map component.

Source: derived here. -/
lemma mapCoefficient_modelMap_f (f : K ⟶ L) (i : ι) :
    ((R.mapCoefficient F).modelMap (S.mapCoefficient F)
      ((F.mapHomologicalComplex c).map f)).f i = F.map ((R.modelMap S f).f i) := by
  rw [mapCoefficient_modelMap, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, zeroModelCoefficientIso_inv_f,
    zeroModelCoefficientIso_hom_f]
  change 𝟙 _ ≫ (F.map ((R.modelMap S f).f i) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

/-- An additive functor takes the split homology projection to a quasi-isomorphism.

Source: derived here. -/
lemma quasiIso_map_homologyProjection :
    QuasiIso ((F.mapHomologicalComplex c).map R.homologyProjection) :=
  (F.mapHomotopyEquiv R.homotopyEquiv).quasiIso_hom

/-- An additive functor takes the split homology section to a quasi-isomorphism.

Source: derived here. -/
lemma quasiIso_map_homologySection :
    QuasiIso ((F.mapHomologicalComplex c).map R.homologySection) :=
  (F.mapHomotopyEquiv R.homotopyEquiv).quasiIso_inv

variable {F} {G : C ⥤ D} [G.Additive]

/-- A natural coefficient transformation gives a map between the canonical zero-differential
coefficient models.

Source: derived here. -/
def coefficientModelMap (H : ι → C) (θ : F ⟶ G) :
    ((zeroDifferentialFunctor c).obj (fun i => F.obj (H i))) ⟶
      ((zeroDifferentialFunctor c).obj (fun i => G.obj (H i))) :=
  (zeroModelCoefficientIso (c := c) F H).inv ≫
    (θ.mapHomologicalComplex c).app (((zeroDifferentialFunctor c).obj H)) ≫
      (zeroModelCoefficientIso (c := c) G H).hom

/-- The coefficient-model map at a degree is the coefficient transformation at the graded object.

Source: derived here. -/
lemma coefficientModelMap_f (H : ι → C) (θ : F ⟶ G) (i : ι) :
    (coefficientModelMap (c := c) H θ).f i = θ.app (H i) := by
  change 𝟙 (F.obj (H i)) ≫ θ.app (H i) ≫ 𝟙 (G.obj (H i)) = _
  simp only [Category.id_comp, Category.comp_id]

/-- The identity coefficient transformation gives the identity model map.

Source: derived here. -/
lemma coefficientModelMap_id (H : ι → C) :
    coefficientModelMap (c := c) H (𝟙 F) =
      𝟙 (((zeroDifferentialFunctor c).obj (fun i => F.obj (H i)))) := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [coefficientModelMap_f]
  rfl

variable {E : C ⥤ D} [E.Additive]

/-- Coefficient-model maps preserve composition of coefficient transformations.

Source: derived here. -/
lemma coefficientModelMap_comp (H : ι → C) (θ : F ⟶ G) (η : G ⟶ E) :
    coefficientModelMap (c := c) H (θ ≫ η) =
      coefficientModelMap (c := c) H θ ≫ coefficientModelMap (c := c) H η := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [coefficientModelMap_f, HomologicalComplex.comp_f,
    coefficientModelMap_f, coefficientModelMap_f]
  rfl

/-- Coefficient-model maps commute with the chain-map model readout.

Source: derived here. -/
lemma coefficientModelMap_modelMap_naturality (f : K ⟶ L) (θ : F ⟶ G) :
    (R.mapCoefficient F).modelMap (S.mapCoefficient F)
        ((F.mapHomologicalComplex c).map f) ≫ coefficientModelMap (c := c) S.H θ =
      coefficientModelMap (c := c) R.H θ ≫ (R.mapCoefficient G).modelMap (S.mapCoefficient G)
        ((G.mapHomologicalComplex c).map f) := by
  apply HomologicalComplex.hom_ext
  intro i
  change
    (((R.mapCoefficient F).modelMap (S.mapCoefficient F)
        ((F.mapHomologicalComplex c).map f)).f i : F.obj (R.H i) ⟶ F.obj (S.H i)) ≫
      ((coefficientModelMap (c := c) S.H θ).f i : F.obj (S.H i) ⟶ G.obj (S.H i)) =
    ((coefficientModelMap (c := c) R.H θ).f i : F.obj (R.H i) ⟶ G.obj (R.H i)) ≫
      (((R.mapCoefficient G).modelMap (S.mapCoefficient G)
        ((G.mapHomologicalComplex c).map f)).f i : G.obj (R.H i) ⟶ G.obj (S.H i))
  rw [mapCoefficient_modelMap_f, coefficientModelMap_f,
    coefficientModelMap_f, mapCoefficient_modelMap_f]
  exact θ.naturality ((R.modelMap S f).f i)

end HomologicalComplex.SplitCycleRows

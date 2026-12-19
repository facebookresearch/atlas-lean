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
# Actual split-row models under arbitrary additive coefficient functors

An additive functor maps the given two native splittings and their original
differential factorization. The image model is compared by an earned native
component isomorphism. Arbitrary natural coefficient transformations commute
with the actual model maps. Exactness, projectivity preservation and global
quasi-isomorphism preservation are not assumed.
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

/-- Let R be actual split-cycle rows of K in an abelian C, and let F be
an arbitrary additive functor to an abelian D. Its image rows use F on the
original objects and maps, and native Splitting.map on both splittings.
The original differential factorization is mapped, not assumed anew. -/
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

/-- Let H : ι → C and F : C ⥤ D be additive. The actual image of the
zero-differential complex on H is isomorphic to the zero-differential
complex on F(H). The native component isomorphisms are identities; the
chain-map equations are proved using F.map_zero. -/
def zeroModelCoefficientIso (H : ι → C) :
    (F.mapHomologicalComplex c).obj (zeroDifferentialModel H c) ≅
      zeroDifferentialModel (fun i => F.obj (H i)) c :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl (F.obj (H i))) (by
    intro i j hij
    change 𝟙 (F.obj (H i)) ≫ 0 = F.map (0 : H i ⟶ H j) ≫ 𝟙 (F.obj (H j))
    simp only [Functor.map_zero, comp_zero, zero_comp])

/-- For additive F and the graded family H in the original shape c, the
earned coefficient-model isomorphism has the actual identity component
on F(H_i) in its forward direction. -/
lemma zeroModelCoefficientIso_hom_f (H : ι → C) (i : ι) :
    (zeroModelCoefficientIso (c := c) F H).hom.f i = 𝟙 (F.obj (H i)) := rfl

/-- For the same additive F,H,c, the inverse coefficient-model comparison
also has the actual identity component on F(H_i). -/
lemma zeroModelCoefficientIso_inv_f (H : ι → C) (i : ι) :
    (zeroModelCoefficientIso (c := c) F H).inv.f i = 𝟙 (F.obj (H i)) := rfl

/-- For actual rows R and arbitrary additive F, the image row projection
is F of the original projection followed by the earned model comparison.
This proves the original coefficient square without a preservation premise. -/
lemma mapCoefficient_homologyProjection :
    (R.mapCoefficient F).homologyProjection =
      (F.mapHomologicalComplex c).map R.homologyProjection ≫
        (zeroModelCoefficientIso (c := c) F R.H).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map ((R.splitting₂ i).r) ≫ F.map (R.p i) =
    F.map ((R.splitting₂ i).r ≫ R.p i) ≫ 𝟙 (F.obj (R.H i))
  simp only [Functor.map_comp, Category.comp_id]

/-- For actual rows R and arbitrary additive F, the image row section
uses the inverse of the earned model comparison followed by F of the
original section. The native mapped Splitting retains both original maps. -/
lemma mapCoefficient_homologySection :
    (R.mapCoefficient F).homologySection =
      (zeroModelCoefficientIso (c := c) F R.H).inv ≫
        (F.mapHomologicalComplex c).map R.homologySection := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map ((R.splitting₁ i).s) ≫ F.map (R.z i) =
    𝟙 (F.obj (R.H i)) ≫ F.map ((R.splitting₁ i).s ≫ R.z i)
  simp only [Functor.map_comp, Category.id_comp]

/-- For actual split rows R,S and f : K ⟶ L, an arbitrary additive F
transports the actual model map by the two earned model isomorphisms.
No identification of F(homology K) with a separate homology object is input. -/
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

/-- For F,R,S,f and original degree i, the image model-map component is
exactly F applied to the original model-map component. The two model
isomorphisms have identity components, so the formula is an actual equality. -/
lemma mapCoefficient_modelMap_f (f : K ⟶ L) (i : ι) :
    ((R.mapCoefficient F).modelMap (S.mapCoefficient F)
      ((F.mapHomologicalComplex c).map f)).f i = F.map ((R.modelMap S f).f i) := by
  rw [mapCoefficient_modelMap, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, zeroModelCoefficientIso_inv_f,
    zeroModelCoefficientIso_hom_f]
  change 𝟙 _ ≫ (F.map ((R.modelMap S f).f i) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

/-- For actual rows R and arbitrary additive F, F of the original split
projection is a native quasi-isomorphism. This special conclusion follows
from native mapHomotopyEquiv on R's constructed equivalence; it makes no
claim that F preserves arbitrary quasi-isomorphisms. -/
lemma quasiIso_map_homologyProjection :
    QuasiIso ((F.mapHomologicalComplex c).map R.homologyProjection) :=
  (F.mapHomotopyEquiv R.homotopyEquiv).quasiIso_hom

/-- The same actual image of the supplied split section is a native
quasi-isomorphism for arbitrary additive F, by the transported actual
homotopy equivalence. No exactness or projectivity preservation is used. -/
lemma quasiIso_map_homologySection :
    QuasiIso ((F.mapHomologicalComplex c).map R.homologySection) :=
  (F.mapHomotopyEquiv R.homotopyEquiv).quasiIso_inv

variable {F} {G : C ⥤ D} [G.Additive]

/-- Let θ : F ⟶ G be an arbitrary natural coefficient transformation
between additive functors. For H : ι → C, its actual map of the two
zero-differential coefficient models is the native mapHomologicalComplex
component transported by the two earned model isomorphisms. -/
def coefficientModelMap (H : ι → C) (θ : F ⟶ G) :
    zeroDifferentialModel (fun i => F.obj (H i)) c ⟶
      zeroDifferentialModel (fun i => G.obj (H i)) c :=
  (zeroModelCoefficientIso (c := c) F H).inv ≫
    (θ.mapHomologicalComplex c).app (zeroDifferentialModel H c) ≫
      (zeroModelCoefficientIso (c := c) G H).hom

/-- For arbitrary θ : F ⟶ G, H : ι → C and original degree i, the
actual coefficient-model map has component θ_(H_i). This is the native
component, with no invertibility or outcome square hypothesis. -/
lemma coefficientModelMap_f (H : ι → C) (θ : F ⟶ G) (i : ι) :
    (coefficientModelMap (c := c) H θ).f i = θ.app (H i) := by
  change 𝟙 (F.obj (H i)) ≫ θ.app (H i) ≫ 𝟙 (G.obj (H i)) = _
  simp only [Category.id_comp, Category.comp_id]

/-- For additive F and graded H, the identity coefficient transformation
gives the identity of the actual zero-differential coefficient model. -/
lemma coefficientModelMap_id (H : ι → C) :
    coefficientModelMap (c := c) H (𝟙 F) = 𝟙 (zeroDifferentialModel (fun i => F.obj (H i)) c) := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [coefficientModelMap_f]
  rfl

variable {E : C ⥤ D} [E.Additive]

/-- For arbitrary θ : F ⟶ G and η : G ⟶ E, actual coefficient-model
maps preserve their composition. The equality uses the original natural
transformation components at H_i, with neither map required to be invertible. -/
lemma coefficientModelMap_comp (H : ι → C) (θ : F ⟶ G) (η : G ⟶ E) :
    coefficientModelMap (c := c) H (θ ≫ η) =
      coefficientModelMap (c := c) H θ ≫ coefficientModelMap (c := c) H η := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [coefficientModelMap_f, HomologicalComplex.comp_f,
    coefficientModelMap_f, coefficientModelMap_f]
  rfl

/-- For actual rows R,S, original f : K ⟶ L and arbitrary θ : F ⟶ G,
the two actual coefficient model maps commute with the original model
readout. The square is precisely θ's native naturality at each original
component of modelMap f; no coefficient inverse or preservation is assumed. -/
lemma coefficientModelMap_modelMap_naturality (f : K ⟶ L) (θ : F ⟶ G) :
    (R.mapCoefficient F).modelMap (S.mapCoefficient F)
        ((F.mapHomologicalComplex c).map f) ≫ coefficientModelMap (c := c) S.H θ =
      coefficientModelMap (c := c) R.H θ ≫ (R.mapCoefficient G).modelMap (S.mapCoefficient G)
        ((G.mapHomologicalComplex c).map f) := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.comp_f, mapCoefficient_modelMap_f, coefficientModelMap_f,
    HomologicalComplex.comp_f, coefficientModelMap_f, mapCoefficient_modelMap_f]
  exact θ.naturality ((R.modelMap S f).f i)

end HomologicalComplex.SplitCycleRows

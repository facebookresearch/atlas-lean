/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowAdditiveCoefficientTransport
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Tactic

/-! Additive functors map split-cycle rows and preserve their homology models. -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace HomologicalComplex

universe u v u' v' w

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {ι : Type w} {c : ComplexShape ι}

/-- The canonical zero-differential homology chart takes the original cycle class
projection to the cycle inclusion. This uses the existing chosen homology data. -/
@[reassoc] lemma zeroDifferentialHomologyIso_π (H : ι → D) (i : ι) :
    ((zeroDifferentialFunctor c).obj H).homologyπ i ≫
        (zeroDifferentialHomologyIso ((zeroDifferentialFunctor c).obj H) i
          (fun _ _ => rfl)).hom =
      ((zeroDifferentialFunctor c).obj H).iCycles i := by
  let Z := (zeroDifferentialFunctor c).obj H
  let hd : ∀ j k, Z.d j k = 0 := fun _ _ => rfl
  let hdata := zeroDifferentialHomologyData Z i hd
  change (Z.sc i).homologyπ ≫ hdata.homologyIso.hom = (Z.sc i).iCycles
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
  exact hdata.cyclesIso_hom_comp_i

namespace SplitCycleRows

variable {K : HomologicalComplex C c} {e : ι ≃ ι} (R : SplitCycleRows K e)
variable (F : C ⥤ D) [F.Additive]

/-- The mapped split-row homotopy model gives the homology isomorphism. -/
def mapHomologyIso (i : ι) :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (R.H i) :=
  (R.mapCoefficient F).homotopyEquiv.toHomologyIso i ≪≫
    zeroDifferentialHomologyIso
      ((zeroDifferentialFunctor c).obj (fun i => F.obj (R.H i))) i (fun _ _ => rfl)

@[simp] lemma mapHomologyIso_hom (i : ι) :
    (R.mapHomologyIso F i).hom = homologyMap (R.mapCoefficient F).homologyProjection i ≫
      (zeroDifferentialHomologyIso
      ((zeroDifferentialFunctor c).obj (fun i => F.obj (R.H i))) i (fun _ _ => rfl)).hom := rfl

/-- Lift the mapped structural cycle inclusion into the canonical cycles object. -/
def mappedCycleLift (i : ι) : F.obj (R.Z i) ⟶ ((F.mapHomologicalComplex c).obj K).cycles i :=
  ((F.mapHomologicalComplex c).obj K).liftCycles (F.map (R.z i)) (e i)
    (ComplexShape.next_eq' c ((R.rel_iff i (e i)).mpr rfl)) (by
      change F.map (R.z i) ≫ F.map (K.d i (e i)) = 0
      rw [← F.map_comp, R.differential_eq, ← Category.assoc, R.zd, Limits.zero_comp, F.map_zero])

@[reassoc] lemma mappedCycleLift_i (i : ι) :
    R.mappedCycleLift F i ≫ ((F.mapHomologicalComplex c).obj K).iCycles i = F.map (R.z i) :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

lemma map_z_homologyProjection (i : ι) :
    F.map (R.z i) ≫ (R.mapCoefficient F).homologyProjection.f i = F.map (R.p i) := by
  change (R.mapCoefficient F).z i ≫ ((R.mapCoefficient F).splitting₂ i).r ≫
    (R.mapCoefficient F).p i = (R.mapCoefficient F).p i
  rw [← Category.assoc, ((R.mapCoefficient F).splitting₂ i).f_r, Category.id_comp]

/-- The homology comparison takes the structural cycle quotient to its mapped quotient. -/
@[reassoc] lemma mappedCycleLift_π_mapHomologyIso (i : ι) :
    (R.mappedCycleLift F i ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i) ≫
      (R.mapHomologyIso F i).hom = F.map (R.p i) := by
  let M := (F.mapHomologicalComplex c).obj K
  let Z := (zeroDifferentialFunctor c).obj (fun i => F.obj (R.H i))
  let P := (R.mapCoefficient F).homologyProjection
  have hd : ∀ j k, Z.d j k = 0 := by
    intro j k
    rfl
  let E : Z.homology i ≅ Z.X i := zeroDifferentialHomologyIso Z i hd
  have hπ : Z.homologyπ i ≫ E.hom = Z.iCycles i := by
    let hdata := zeroDifferentialHomologyData Z i hd
    change (Z.sc i).homologyπ ≫ hdata.homologyIso.hom = (Z.sc i).iCycles
    rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
    exact hdata.cyclesIso_hom_comp_i
  change (R.mappedCycleLift F i ≫ M.homologyπ i) ≫ (homologyMap P i ≫ E.hom) =
    F.map (R.p i)
  rw [← Category.assoc]
  calc
    ((R.mappedCycleLift F i ≫ M.homologyπ i) ≫ homologyMap P i) ≫ E.hom =
        (R.mappedCycleLift F i ≫ (cyclesMap P i ≫ Z.homologyπ i)) ≫ E.hom := by
      rw [Category.assoc (R.mappedCycleLift F i) (M.homologyπ i) (homologyMap P i),
        HomologicalComplex.homologyπ_naturality]
    _ = R.mappedCycleLift F i ≫ (cyclesMap P i ≫ (Z.homologyπ i ≫ E.hom)) := by
      rw [Category.assoc (R.mappedCycleLift F i) (cyclesMap P i ≫ Z.homologyπ i) E.hom,
        Category.assoc (cyclesMap P i) (Z.homologyπ i) E.hom]
    _ = R.mappedCycleLift F i ≫ (cyclesMap P i ≫ Z.iCycles i) := by
      rw [hπ]
    _ = R.mappedCycleLift F i ≫ (M.iCycles i ≫ P.f i) := by
      rw [HomologicalComplex.cyclesMap_i]
    _ = (R.mappedCycleLift F i ≫ M.iCycles i) ≫ P.f i := (Category.assoc _ _ _).symm
    _ = F.map (R.z i) ≫ P.f i := by rw [mappedCycleLift_i]
    _ = F.map (R.p i) := map_z_homologyProjection R F i

/-- Structural cycles cover mapped homology through an epic quotient map. -/
instance mappedCycleLift_π_epi (i : ι) :
    Epi (R.mappedCycleLift F i ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i) := by
  let E := R.mapHomologyIso F i
  letI : Epi (F.map (R.p i)) := ((R.mapCoefficient F).splitting₁ i).shortExact.epi_g
  have h : R.mappedCycleLift F i ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i =
      F.map (R.p i) ≫ E.inv := by
    apply (cancel_mono E.hom).1
    rw [mappedCycleLift_π_mapHomologyIso, Category.assoc, E.inv_hom_id, Category.comp_id]
  rw [h]
  infer_instance

lemma mappedCycleLift_naturality {L : HomologicalComplex C c} {e' : ι ≃ ι}
    (S : SplitCycleRows L e') (f : K ⟶ L) (i : ι) (z : R.Z i ⟶ S.Z i)
    (hz : z ≫ S.z i = R.z i ≫ f.f i) :
    R.mappedCycleLift F i ≫ cyclesMap ((F.mapHomologicalComplex c).map f) i =
      F.map z ≫ S.mappedCycleLift F i := by
  apply (cancel_mono (((F.mapHomologicalComplex c).obj L).iCycles i)).1
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, mappedCycleLift_i,
    Category.assoc, mappedCycleLift_i]
  change F.map (R.z i) ≫ F.map (f.f i) = F.map z ≫ F.map (S.z i)
  rw [← F.map_comp, ← F.map_comp, hz]

/-- The homology comparison is natural for maps of structural cycle quotients. -/
lemma mapHomologyIso_hom_naturality {L : HomologicalComplex C c} {e' : ι ≃ ι}
    (S : SplitCycleRows L e') (f : K ⟶ L) (i : ι)
    (z : R.Z i ⟶ S.Z i) (h : R.H i ⟶ S.H i)
    (hz : z ≫ S.z i = R.z i ≫ f.f i) (hp : R.p i ≫ h = z ≫ S.p i) :
    homologyMap ((F.mapHomologicalComplex c).map f) i ≫ (S.mapHomologyIso F i).hom =
      (R.mapHomologyIso F i).hom ≫ F.map h := by
  let M := (F.mapHomologicalComplex c).obj K
  let N := (F.mapHomologicalComplex c).obj L
  let fF := (F.mapHomologicalComplex c).map f
  apply (cancel_epi (R.mappedCycleLift F i ≫ M.homologyπ i)).1
  calc
    (R.mappedCycleLift F i ≫ M.homologyπ i) ≫
        (homologyMap fF i ≫ (S.mapHomologyIso F i).hom) =
      ((R.mappedCycleLift F i ≫ cyclesMap fF i) ≫ N.homologyπ i) ≫
        (S.mapHomologyIso F i).hom := by
      rw [← Category.assoc, Category.assoc (R.mappedCycleLift F i) (M.homologyπ i)
        (homologyMap fF i), HomologicalComplex.homologyπ_naturality,
        ← Category.assoc (R.mappedCycleLift F i) (cyclesMap fF i) (N.homologyπ i)]
    _ = ((F.map z ≫ S.mappedCycleLift F i) ≫ N.homologyπ i) ≫
        (S.mapHomologyIso F i).hom := by rw [mappedCycleLift_naturality R F S f i z hz]
    _ = F.map z ≫ F.map (S.p i) := by
      rw [Category.assoc (F.map z) (S.mappedCycleLift F i) (N.homologyπ i),
        Category.assoc (F.map z) (S.mappedCycleLift F i ≫ N.homologyπ i)
          (S.mapHomologyIso F i).hom, mappedCycleLift_π_mapHomologyIso]
    _ = F.map (R.p i) ≫ F.map h := by rw [← F.map_comp, ← hp, F.map_comp]
    _ = (R.mappedCycleLift F i ≫ M.homologyπ i) ≫
        ((R.mapHomologyIso F i).hom ≫ F.map h) := by
      rw [← Category.assoc, mappedCycleLift_π_mapHomologyIso]

end SplitCycleRows
end HomologicalComplex

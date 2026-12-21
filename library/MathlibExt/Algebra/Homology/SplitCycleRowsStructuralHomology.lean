/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowsEndpointHomology

/-!
# The earned native-homology chart of an arbitrary supplied split row

The supplied homotopy model gives a structural homology isomorphism. Its
native cycle-quotient characteristic fixes the actual original homology
factor even when the structural H objects are not literally the native
homology objects. The constructed good-truncation inclusion preserves that
factor in every retained degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex₂

namespace HomologicalComplex.SplitCycleRows

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- The actual supplied split homotopy model identifies native homology with structural H. -/
def structuralHomologyIso (i : ι) : K.homology i ≅ R.H i :=
  R.homotopyEquiv.toHomologyIso i ≪≫ zeroDifferentialHomologyIso
    ((zeroDifferentialFunctor c).obj R.H) i (fun _ _ => rfl)

/-- The structural homology chart has the original supplied cycle-quotient characteristic. -/
@[reassoc]
lemma toNativeCycles_π_structuralHomologyIso (i : ι) :
    (R.toNativeCycles i ≫ K.homologyπ i) ≫ (R.structuralHomologyIso i).hom = R.p i := by
  let Z := (zeroDifferentialFunctor c).obj R.H
  let P := R.homologyProjection
  let E := zeroDifferentialHomologyIso
    ((zeroDifferentialFunctor c).obj R.H) i (fun _ _ => rfl)
  change (R.toNativeCycles i ≫ K.homologyπ i) ≫ (homologyMap P i ≫ E.hom) = _
  calc
    (R.toNativeCycles i ≫ K.homologyπ i) ≫ (homologyMap P i ≫ E.hom) =
        ((R.toNativeCycles i ≫ cyclesMap P i) ≫ Z.homologyπ i) ≫ E.hom := by
      simp only [Category.assoc]
      rw [← Category.assoc (K.homologyπ i) (homologyMap P i) E.hom,
        HomologicalComplex.homologyπ_naturality]
      simp only [Category.assoc]
    _ = R.toNativeCycles i ≫ cyclesMap P i ≫ Z.iCycles i := by
      simp only [Category.assoc]
      rw [zeroDifferentialHomologyIso_π]
    _ = R.toNativeCycles i ≫ K.iCycles i ≫ P.f i := by
      rw [HomologicalComplex.cyclesMap_i]
    _ = R.z i ≫ P.f i := by rw [← Category.assoc, R.toNativeCycles_iCycles]
    _ = R.p i := by
      change R.z i ≫ ((R.splitting₂ i).r ≫ R.p i) = R.p i
      rw [← Category.assoc, (R.splitting₂ i).f_r, Category.id_comp]

/-- The structural chart keeps the native homology projection explicitly. -/
@[reassoc]
lemma homologyπ_structuralHomologyIso (i : ι) :
    K.homologyπ i ≫ (R.structuralHomologyIso i).hom =
      (R.nativeCyclesIso i).inv ≫ R.p i := by
  apply (cancel_epi (R.nativeCyclesIso i).hom).1
  rw [← Category.assoc, R.toNativeCycles_π_structuralHomologyIso,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The native-homology chart is natural in an actual map of structural cycle quotients. -/
@[reassoc]
lemma structuralHomologyIso_naturality {L : HomologicalComplex C c} {e' : ι ≃ ι}
    (S : SplitCycleRows L e') (f : K ⟶ L) (i : ι)
    (z : R.Z i ⟶ S.Z i) (h : R.H i ⟶ S.H i)
    (hz : z ≫ S.z i = R.z i ≫ f.f i) (hp : R.p i ≫ h = z ≫ S.p i) :
    homologyMap f i ≫ (S.structuralHomologyIso i).hom =
      (R.structuralHomologyIso i).hom ≫ h := by
  have hc : cyclesMap f i ≫ (S.nativeCyclesIso i).inv =
      (R.nativeCyclesIso i).inv ≫ z := by
    apply (cancel_mono (S.nativeCyclesIso i).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← R.nativeCyclesIso_naturality S f i z hz]
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply (cancel_epi (K.homologyπ i)).1
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality,
    Category.assoc, S.homologyπ_structuralHomologyIso, ← Category.assoc, hc,
    Category.assoc, ← hp, ← R.homologyπ_structuralHomologyIso]
  simp only [Category.assoc]

end HomologicalComplex.SplitCycleRows

namespace HomologicalComplex.SplitCycleRows

universe u v

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K : ChainComplex C ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e) (i : ℤ)
  [IsIso (R.z i)]

/-- The endpoint native homology data compute the same earned structural chart. -/
lemma structuralHomologyIso_eq_endpointHomologyData :
    R.structuralHomologyIso i = (R.endpointHomologyData i).right.homologyIso := by
  apply Iso.ext
  apply (cancel_epi (K.homologyπ i)).1
  rw [R.homologyπ_structuralHomologyIso, R.endpointHomologyData_π]
  rw [← R.z_endpointHomologyProjection, ← Category.assoc, R.nativeCyclesIso_inv_z]

end HomologicalComplex.SplitCycleRows

namespace HomologicalComplex.SplitCycleRows

universe u v

open CategoryTheory Limits HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K : ChainComplex Cᵒᵖ ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e) (n i : ℤ)

/-- The actual good-truncation inclusion preserves the earned original structural H chart. -/
@[reassoc]
lemma goodTrunc_structuralHomologyIso_naturality :
    homologyMap (rowGoodTruncGEι K n) i ≫ (R.structuralHomologyIso i).hom =
      ((R.goodTruncGE n).structuralHomologyIso i).hom ≫
        R.goodTruncHomologyInclusion n i :=
  (R.goodTruncGE n).structuralHomologyIso_naturality R (rowGoodTruncGEι K n) i
    (R.goodTruncCycleInclusion n i) (R.goodTruncHomologyInclusion n i)
    (R.goodTruncCycleInclusion_z n i) (R.goodTrunc_p_homologyInclusion n i)

/-- Retained structural H charts give the actual original inclusion homology comparison. -/
lemma goodTrunc_structuralHomologyIso_inverse_square (hi : n ≤ i) :
    (R.goodTruncHomologyIso n i hi).inv ≫
      ((R.goodTruncGE n).structuralHomologyIso i).inv ≫
        homologyMap (rowGoodTruncGEι K n) i = (R.structuralHomologyIso i).inv := by
  let E := (R.goodTruncGE n).structuralHomologyIso i
  let E' := R.structuralHomologyIso i
  let q := R.goodTruncHomologyIso n i hi
  apply (cancel_mono E'.hom).1
  simp only [Category.assoc, E'.inv_hom_id]
  rw [R.goodTrunc_structuralHomologyIso_naturality,
    ← R.goodTruncHomologyIso_hom n i hi]
  change q.inv ≫ E.inv ≫ E.hom ≫ q.hom = 𝟙 _
  rw [E.inv_hom_id_assoc, q.inv_hom_id]

end HomologicalComplex.SplitCycleRows

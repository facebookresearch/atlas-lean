/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowFunctorHomology

/-!
# Structural split cycles and the native cycles object

The second supplied splitting identifies its structural cycles with the
kernel of the original differential. The identification is constructed
from the actual cycle inclusion and its supplied retraction. No choice of
a new splitting, projectivity assumption, or prescribed comparison occurs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace HomologicalComplex.SplitCycleRows

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- The supplied structural cycles are killed by the original differential. -/
@[reassoc]
lemma z_differential (i : ι) : R.z i ≫ K.d i (e i) = 0 := by
  rw [R.differential_eq]
  simp only [← Category.assoc, R.zd, Limits.zero_comp]

/-- The supplied structural cycle inclusion lifts to the actual native kernel. -/
def toNativeCycles (i : ι) : R.Z i ⟶ K.cycles i :=
  K.liftCycles (R.z i) (e i)
    (ComplexShape.next_eq' c ((R.rel_iff i (e i)).mpr rfl)) (R.z_differential i)

/-- The constructed lift has the original structural inclusion as its characteristic. -/
@[reassoc (attr := simp)]
lemma toNativeCycles_iCycles (i : ι) : R.toNativeCycles i ≫ K.iCycles i = R.z i :=
  K.liftCycles_i _ _ _ _

/-- The native cycle inclusion is killed by the supplied term-to-boundaries map. -/
@[reassoc]
lemma iCycles_d (i : ι) : K.iCycles i ≫ R.d i = 0 := by
  letI : Mono (R.b (e i)) := (R.splitting₁ (e i)).mono_f
  letI : Mono (R.z (e i)) := (R.splitting₂ (e i)).mono_f
  apply (cancel_mono (R.b (e i) ≫ R.z (e i))).1
  rw [Category.assoc, ← R.differential_eq, K.iCycles_d, Limits.zero_comp]

/-- Retracting a native cycle recovers its original inclusion into the complex term. -/
@[reassoc]
lemma iCycles_r_z (i : ι) :
    K.iCycles i ≫ (R.splitting₂ i).r ≫ R.z i = K.iCycles i := by
  calc
    K.iCycles i ≫ (R.splitting₂ i).r ≫ R.z i =
        K.iCycles i ≫ ((R.splitting₂ i).r ≫ R.z i + R.d i ≫ (R.splitting₂ i).s) := by
      simp only [Preadditive.comp_add, Category.assoc,
        R.iCycles_d_assoc, Limits.zero_comp, add_zero]
    _ = K.iCycles i := by rw [(R.splitting₂ i).id, Category.comp_id]

/-- Structural cycles identify with the native cycles through the supplied splitting. -/
def nativeCyclesIso (i : ι) : R.Z i ≅ K.cycles i where
  hom := R.toNativeCycles i
  inv := K.iCycles i ≫ (R.splitting₂ i).r
  hom_inv_id := by
    rw [← Category.assoc, R.toNativeCycles_iCycles, (R.splitting₂ i).f_r]
  inv_hom_id := by
    apply (cancel_mono (K.iCycles i)).1
    simp only [Category.assoc, R.toNativeCycles_iCycles, R.iCycles_r_z,
      Category.id_comp]

/-- The structural-to-native cycle chart retains the original cycle inclusion. -/
@[reassoc (attr := simp)]
lemma nativeCyclesIso_hom_iCycles (i : ι) :
    (R.nativeCyclesIso i).hom ≫ K.iCycles i = R.z i :=
  R.toNativeCycles_iCycles i

/-- The inverse native cycle chart retains the same original inclusion. -/
@[reassoc (attr := simp)]
lemma nativeCyclesIso_inv_z (i : ι) :
    (R.nativeCyclesIso i).inv ≫ R.z i = K.iCycles i :=
  R.iCycles_r_z i

/-- Maps of the supplied structural cycles induce the actual native cycle square. -/
@[reassoc]
lemma nativeCyclesIso_naturality {L : HomologicalComplex C c} {e' : ι ≃ ι}
    (S : SplitCycleRows L e') (f : K ⟶ L) (i : ι) (z : R.Z i ⟶ S.Z i)
    (hz : z ≫ S.z i = R.z i ≫ f.f i) :
    (R.nativeCyclesIso i).hom ≫ cyclesMap f i =
      z ≫ (S.nativeCyclesIso i).hom := by
  apply (cancel_mono (L.iCycles i)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    R.nativeCyclesIso_hom_iCycles_assoc, S.nativeCyclesIso_hom_iCycles, hz]

/-- The supplied neighbour permutation is the actual integer predecessor. -/
lemma downEquiv_apply {K : ChainComplex C ℤ} {e : ℤ ≃ ℤ}
    (R : SplitCycleRows K e) (i : ℤ) : e i = i - 1 := by
  apply (R.rel_iff i (i - 1)).mp
  change i - 1 + 1 = i
  omega

end HomologicalComplex.SplitCycleRows

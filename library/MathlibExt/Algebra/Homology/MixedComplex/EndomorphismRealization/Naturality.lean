/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.RepresentativeObstruction

/-!
# Naturality of the endomorphism representative obstruction

A commuting map between endomorphisms induces the actual mixed-complex map,
a kernel map and a coimage map. The degree-zero homology and joint-kernel
charts preserve the original map. Consequently the representative-obstruction
isomorphism is natural, so matrix and coefficient calculations can be made
in the ordinary coimage of the original endomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex.EndomorphismRealization

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The coimage map induced by a commuting endomorphism square. -/
def coimageMap {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) : Abelian.coimage d ⟶ Abelian.coimage e :=
  cokernel.map (kernel.ι d) (kernel.ι e) (kernel.map d e p p hp) p (by
    symm
    simp only [kernel.map, kernel.lift_ι])

/-- The coimage map preserves the original quotient maps. -/
@[reassoc]
lemma coimageMap_π {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) :
    Abelian.coimage.π d ≫ coimageMap p hp = p ≫ Abelian.coimage.π e := by
  simp only [Abelian.coimage.π, coimageMap, cokernel.map, cokernel.π_desc]

/-- The identity square induces the identity coimage map. -/
@[simp]
lemma coimageMap_id (V : C) (d : V ⟶ V) :
    coimageMap (d := d) (e := d) (𝟙 V)
        (by simp only [Category.comp_id, Category.id_comp]) =
      𝟙 (Abelian.coimage d) := by
  apply (cancel_epi (Abelian.coimage.π d)).1
  rw [coimageMap_π, Category.id_comp, Category.comp_id]

/-- Coimage maps retain the original composition of commuting squares. -/
lemma coimageMap_comp {U V W : C} {d : U ⟶ U} {e : V ⟶ V} {f : W ⟶ W}
    (p : U ⟶ V) (q : V ⟶ W) (hp : d ≫ p = p ≫ e) (hq : e ≫ q = q ≫ f) :
    coimageMap (p ≫ q) (square_comp p q hp hq) = coimageMap p hp ≫ coimageMap q hq := by
  apply (cancel_epi (Abelian.coimage.π d)).1
  simp only [Category.assoc, coimageMap_π, coimageMap_π_assoc]

/-- The ordinary degree-zero homology chart retains the commuting component map. -/
lemma homologyZeroIso_naturality {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) :
    HomologicalComplex.homologyMap (map p hp).underlying 0 ≫
        (homologyZeroIso W e).hom =
      (homologyZeroIso V d).hom ≫ p := by
  apply (cancel_epi ((mixed V d).underlying.homologyπ 0)).1
  calc
    (mixed V d).underlying.homologyπ 0 ≫
        (HomologicalComplex.homologyMap (map p hp).underlying 0 ≫
          (homologyZeroIso W e).hom) =
      (HomologicalComplex.cyclesMap (map p hp).underlying 0 ≫
        (mixed W e).underlying.homologyπ 0) ≫ (homologyZeroIso W e).hom := by
      rw [← Category.assoc, HomologicalComplex.homologyπ_naturality]
    _ = HomologicalComplex.cyclesMap (map p hp).underlying 0 ≫
        (mixed W e).underlying.iCycles 0 := by
      rw [Category.assoc, homologyπ_homologyZeroIso]
    _ = (mixed V d).underlying.iCycles 0 ≫ p := by
      rw [HomologicalComplex.cyclesMap_i, map_f]
    _ = (mixed V d).underlying.homologyπ 0 ≫
        ((homologyZeroIso V d).hom ≫ p) := by
      rw [← Category.assoc, homologyπ_homologyZeroIso]

/-- The B-kernel homology chart also retains the original commuting component map. -/
lemma homologyBKernelZeroIso_naturality {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) :
    homologyBKernelMap (map p hp) 0 ≫ (homologyBKernelZeroIso W e).hom =
      (homologyBKernelZeroIso V d).hom ≫ p := by
  calc
    homologyBKernelMap (map p hp) 0 ≫ (homologyBKernelZeroIso W e).hom =
        (homologyBKernelMap (map p hp) 0 ≫ kernel.ι ((mixed W e).homologyB 0)) ≫
          (homologyZeroIso W e).hom := by
      rw [homologyBKernelZeroIso_hom, ← Category.assoc]
    _ = (kernel.ι ((mixed V d).homologyB 0) ≫
        HomologicalComplex.homologyMap (map p hp).underlying 0) ≫
          (homologyZeroIso W e).hom := by
      rw [homologyBKernelMap_ι]
    _ = kernel.ι ((mixed V d).homologyB 0) ≫
        ((homologyZeroIso V d).hom ≫ p) := by
      rw [Category.assoc, homologyZeroIso_naturality]
    _ = (homologyBKernelZeroIso V d).hom ≫ p := by
      rw [← Category.assoc, homologyBKernelZeroIso_hom]

/-- The joint-kernel chart is the native kernel map of the commuting square. -/
lemma jointKernelZeroIso_naturality {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) :
    jointCyclesMap (map p hp) 0 ≫ (jointKernelZeroIso W e).hom =
      (jointKernelZeroIso V d).hom ≫ kernel.map d e p p hp := by
  apply (cancel_mono (kernel.ι e)).1
  calc
    (jointCyclesMap (map p hp) 0 ≫ (jointKernelZeroIso W e).hom) ≫ kernel.ι e =
        jointCyclesMap (map p hp) 0 ≫ kernel.ι (jointCyclesArrow (mixed W e) 0) := by
      rw [Category.assoc, jointKernelZeroIso_hom_ι]
    _ = kernel.ι (jointCyclesArrow (mixed V d) 0) ≫ p := by
      rw [jointCyclesMap_ι, map_f]
    _ = ((jointKernelZeroIso V d).hom ≫ kernel.ι d) ≫ p := by
      rw [jointKernelZeroIso_hom_ι]
    _ = ((jointKernelZeroIso V d).hom ≫ kernel.map d e p p hp) ≫ kernel.ι e := by
      simp only [Category.assoc, kernel.map, kernel.lift_ι]

/-- The actual representative-obstruction chart is natural on commuting endomorphism maps. -/
lemma defectCoimageIso_naturality {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) :
    closedRepresentativeDefectMap (map p hp) 0 ≫ (defectCoimageIso W e).hom =
      (defectCoimageIso V d).hom ≫ coimageMap p hp := by
  apply (cancel_epi (cokernel.π (jointToHomologyBKernel (mixed V d) 0))).1
  calc
    cokernel.π (jointToHomologyBKernel (mixed V d) 0) ≫
        (closedRepresentativeDefectMap (map p hp) 0 ≫ (defectCoimageIso W e).hom) =
      homologyBKernelMap (map p hp) 0 ≫
        (cokernel.π (jointToHomologyBKernel (mixed W e) 0) ≫
          (defectCoimageIso W e).hom) := by
      rw [← Category.assoc, closedRepresentativeDefectMap_π, Category.assoc]
    _ = homologyBKernelMap (map p hp) 0 ≫
        ((homologyBKernelZeroIso W e).hom ≫ Abelian.coimage.π e) := by
      rw [defectCoimageIso_π]
    _ = ((homologyBKernelZeroIso V d).hom ≫ p) ≫ Abelian.coimage.π e := by
      rw [← Category.assoc, homologyBKernelZeroIso_naturality]
    _ = (homologyBKernelZeroIso V d).hom ≫
        (Abelian.coimage.π d ≫ coimageMap p hp) := by
      rw [Category.assoc, coimageMap_π]
    _ = cokernel.π (jointToHomologyBKernel (mixed V d) 0) ≫
        ((defectCoimageIso V d).hom ≫ coimageMap p hp) := by
      rw [← Category.assoc, defectCoimageIso_π, Category.assoc]

end MixedComplex.EndomorphismRealization

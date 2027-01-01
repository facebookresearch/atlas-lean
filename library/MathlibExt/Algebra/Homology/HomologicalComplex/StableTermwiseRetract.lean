/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Additive

/-!
# Stable termwise retracts of arbitrary complexes

The induced differential follows the inclusion, the original differential and the
termwise retraction. Stability makes its square zero and the inclusion a chain map.
Functor transport preserves the splitting and stability equations and uses preservation
of zero morphisms to form the mapped original complex.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w uD vD

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {ι : Type w} {c : ComplexShape ι}

/-- Split termwise inclusions whose images are stable under the original differential. -/
structure StableTermwiseRetract (K : HomologicalComplex C c) where
  /-- The supplied retract object in each original degree. -/
  S : ι → C
  /-- The supplied inclusion into each original term. -/
  s : ∀ i, S i ⟶ K.X i
  /-- The supplied retraction from each original term. -/
  r : ∀ i, K.X i ⟶ S i
  /-- Each supplied inclusion is split by its termwise retraction. -/
  s_r : ∀ i, s i ≫ r i = 𝟙 (S i)
  /-- The original differential carries each included term into the next included term. -/
  stable : ∀ i j, s i ≫ K.d i j ≫ r j ≫ s j = s i ≫ K.d i j

namespace StableTermwiseRetract

variable {K : HomologicalComplex C c} (R : StableTermwiseRetract K)

/-- The induced differential uses the original differential between the supplied terms. -/
def differential (i j : ι) : R.S i ⟶ R.S j :=
  R.s i ≫ K.d i j ≫ R.r j

/-- The induced differential vanishes away from the original shape relation. -/
lemma differential_eq_zero (i j : ι) (h : ¬ c.Rel i j) : R.differential i j = 0 := by
  simp only [differential, K.shape i j h, zero_comp, comp_zero]

/-- Stability reduces consecutive induced differentials to the original zero composite. -/
lemma differential_comp_differential (i j k : ι) (hij : c.Rel i j) (hjk : c.Rel j k) :
    R.differential i j ≫ R.differential j k = 0 := by
  change (R.s i ≫ K.d i j ≫ R.r j) ≫ (R.s j ≫ K.d j k ≫ R.r k) = 0
  calc
    _ = (R.s i ≫ K.d i j ≫ R.r j ≫ R.s j) ≫ K.d j k ≫ R.r k := by
      simp only [Category.assoc]
    _ = (R.s i ≫ K.d i j) ≫ K.d j k ≫ R.r k := by rw [R.stable i j]
    _ = R.s i ≫ (K.d i j ≫ K.d j k) ≫ R.r k := by simp only [Category.assoc]
    _ = 0 := by simp only [K.d_comp_d' i j k hij hjk, zero_comp, comp_zero]

/-- The supplied stable termwise retract is an actual complex of the original shape. -/
def complex : HomologicalComplex C c where
  X := R.S
  d := R.differential
  shape := R.differential_eq_zero
  d_comp_d' := R.differential_comp_differential

/-- The original termwise inclusions form a genuine inclusion chain map. -/
def inclusion : R.complex ⟶ K where
  f := R.s
  comm' i j _ := by
    change R.s i ≫ K.d i j = (R.s i ≫ K.d i j ≫ R.r j) ≫ R.s j
    simpa only [Category.assoc] using (R.stable i j).symm

/-- The inclusion retains the originally supplied component in each degree. -/
@[simp]
lemma inclusion_f (i : ι) : R.inclusion.f i = R.s i := rfl

/-- The constructed inclusion is monic because its components have supplied retractions. -/
instance inclusion_mono : Mono R.inclusion where
  right_cancellation {L} f g h := by
    apply HomologicalComplex.hom_ext
    intro i
    let fi : L.X i ⟶ R.S i := f.f i
    let gi : L.X i ⟶ R.S i := g.f i
    change fi = gi
    have hi := congrArg (fun a : L ⟶ K => a.f i) h
    change fi ≫ R.s i = gi ≫ R.s i at hi
    have hr := congrArg (fun a : L.X i ⟶ K.X i => a ≫ R.r i) hi
    have hcancel (a : L.X i ⟶ R.S i) : (a ≫ R.s i) ≫ R.r i = a :=
      (Category.assoc a (R.s i) (R.r i)).trans
        ((congrArg (fun b : R.S i ⟶ R.S i => a ≫ b) (R.s_r i)).trans
          (Category.comp_id a))
    exact (hcancel fi).symm.trans (hr.trans (hcancel gi))

/-- The termwise retraction followed by inclusion is the original term projector. -/
def projector (i : ι) : K.X i ⟶ K.X i := R.r i ≫ R.s i

/-- The supplied split inclusions give actual idempotent term projectors. -/
lemma projector_idempotent (i : ι) : R.projector i ≫ R.projector i = R.projector i := by
  calc
    _ = R.r i ≫ (R.s i ≫ R.r i) ≫ R.s i := by simp only [projector, Category.assoc]
    _ = R.projector i := by rw [R.s_r i]; simp only [Category.id_comp, projector]

/-- The induced projectors retain the original differential stability equation. -/
lemma projector_stable (i j : ι) :
    R.projector i ≫ K.d i j ≫ R.projector j = R.projector i ≫ K.d i j := by
  calc
    _ = R.r i ≫ (R.s i ≫ K.d i j ≫ R.r j ≫ R.s j) := by
      simp only [projector, Category.assoc]
    _ = R.r i ≫ (R.s i ≫ K.d i j) := by rw [R.stable i j]
    _ = R.projector i ≫ K.d i j := by simp only [projector, Category.assoc]

variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Zero-preserving coefficients map the supplied split and stable termwise data. -/
def map : StableTermwiseRetract ((F.mapHomologicalComplex c).obj K) where
  S i := F.obj (R.S i)
  s i := F.map (R.s i)
  r i := F.map (R.r i)
  s_r i := by
    change F.map (R.s i) ≫ F.map (R.r i) = 𝟙 (F.obj (R.S i))
    rw [← F.map_comp, R.s_r i, F.map_id]
  stable i j := by
    change F.map (R.s i) ≫ F.map (K.d i j) ≫ F.map (R.r j) ≫ F.map (R.s j) =
      F.map (R.s i) ≫ F.map (K.d i j)
    simpa only [F.map_comp] using
      congrArg (fun a : R.S i ⟶ K.X j => F.map a) (R.stable i j)

/-- The induced differential after coefficients is the image of the original induced map. -/
lemma map_differential (i j : ι) :
    (R.map F).differential i j = F.map (R.differential i j) := by
  change F.map (R.s i) ≫ F.map (K.d i j) ≫ F.map (R.r j) =
    F.map (R.s i ≫ K.d i j ≫ R.r j)
  simp only [F.map_comp]

/-- The term projector after coefficients is the image of the original term projector. -/
lemma map_projector (i : ι) : (R.map F).projector i = F.map (R.projector i) := by
  change F.map (R.r i) ≫ F.map (R.s i) = F.map (R.r i ≫ R.s i)
  simp only [F.map_comp]

/-- Identity components identify the mapped complex with the complex of the mapped data. -/
def mapComplexIso : CategoryTheory.Iso ((F.mapHomologicalComplex c).obj R.complex)
    (R.map F).complex :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl (F.obj (R.S i))) (by
    intro i j _
    let f : F.obj (R.S i) ⟶ F.obj (R.S j) := (R.map F).differential i j
    let g : F.obj (R.S i) ⟶ F.obj (R.S j) := F.map (R.differential i j)
    change 𝟙 (F.obj (R.S i)) ≫ f = g ≫ 𝟙 (F.obj (R.S j))
    have hf : f = g := R.map_differential F i j
    exact (Category.id_comp f).trans (hf.trans (Category.comp_id g).symm))

/-- The forward coefficient comparison retains identity components. -/
@[simp]
lemma mapComplexIso_hom_f (i : ι) :
    (R.mapComplexIso F).hom.f i = 𝟙 (F.obj (R.S i)) := rfl

/-- The inverse coefficient comparison retains identity components. -/
@[simp]
lemma mapComplexIso_inv_f (i : ι) :
    (R.mapComplexIso F).inv.f i = 𝟙 (F.obj (R.S i)) := rfl

/-- The constructed inclusion commutes with the original coefficient map and comparison. -/
lemma map_inclusion :
    (R.mapComplexIso F).hom ≫ (R.map F).inclusion =
      (F.mapHomologicalComplex c).map R.inclusion := by
  apply HomologicalComplex.hom_ext
  intro i
  change (𝟙 (F.obj (R.S i))) ≫ F.map (R.s i) = F.map (R.s i)
  exact Category.id_comp _

end StableTermwiseRetract

end HomologicalComplex

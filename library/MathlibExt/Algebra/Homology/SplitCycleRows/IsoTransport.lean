/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.ChartNaturality

/-!
# Transport of specified split-cycle rows along an actual chain isomorphism

The boundary, cycle and representative objects are retained. The original
term inclusion is postcomposed by the chain isomorphism, and the outgoing
boundary map is precomposed by its inverse. These maps construct the new
splittings and their projector, kernel, cokernel and homology equations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {e : ι ≃ ι}
  {K L T : HomologicalComplex C c} (R : SplitCycleRows K e)

/-- Transport the actual two splittings along the specified original chain isomorphism. -/
def transport (u : K ≅ L) : SplitCycleRows L e where
  B := R.B
  Z := R.Z
  H := R.H
  b := R.b
  p := R.p
  z i := R.z i ≫ u.hom.f i
  d i := u.inv.f i ≫ R.d i
  bp := R.bp
  zd i := by
    simp only [Category.assoc,
      ((HomologicalComplex.eval C c i).mapIso u).hom_inv_id_assoc, R.zd]
  splitting₁ := R.splitting₁
  splitting₂ i :=
    { r := u.inv.f i ≫ (R.splitting₂ i).r
      s := (R.splitting₂ i).s ≫ u.hom.f i
      f_r := by
        simp only [Category.assoc,
          ((HomologicalComplex.eval C c i).mapIso u).hom_inv_id_assoc,
          (R.splitting₂ i).f_r]
      s_g := by
        simp only [Category.assoc,
          ((HomologicalComplex.eval C c i).mapIso u).hom_inv_id_assoc,
          (R.splitting₂ i).s_g]
      id := by
        calc
          _ = u.inv.f i ≫
              ((R.splitting₂ i).r ≫ R.z i + R.d i ≫ (R.splitting₂ i).s) ≫
              u.hom.f i := by
            simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
          _ = 𝟙 (L.X i) := by
            rw [(R.splitting₂ i).id]
            simp only [Category.id_comp,
              ((HomologicalComplex.eval C c i).mapIso u).inv_hom_id] }
  differential_eq i := by
    have h := congrArg (fun t => u.inv.f i ≫ t) (u.hom.comm i (e i))
    simp only [Category.assoc,
      ((HomologicalComplex.eval C c i).mapIso u).inv_hom_id_assoc] at h
    rw [R.differential_eq] at h
    simpa only [Category.assoc] using h
  rel_iff := R.rel_iff

/-- The chain isomorphism gives a structural morphism to the transported chosen splittings. -/
def transportMorphism (u : K ≅ L) : Morphism R (R.transport u) u.hom where
  Bmap i := 𝟙 (R.B i)
  Zmap i := 𝟙 (R.Z i)
  Hmap i := 𝟙 (R.H i)
  b_naturality i := by simp only [transport, Category.comp_id, Category.id_comp]
  p_naturality i := by simp only [transport, Category.comp_id, Category.id_comp]
  z_naturality i := by simp only [transport, Category.id_comp]
  d_naturality i := by
    simp only [transport, Category.comp_id, Category.assoc,
      ((HomologicalComplex.eval C c i).mapIso u).hom_inv_id_assoc]
  r₁_naturality i := by simp only [transport, Category.comp_id, Category.id_comp]
  s₁_naturality i := by simp only [transport, Category.comp_id, Category.id_comp]
  r₂_naturality i := by
    simp only [transport, Category.comp_id, Category.assoc,
      ((HomologicalComplex.eval C c i).mapIso u).hom_inv_id_assoc]
  s₂_naturality i := by simp only [transport, Category.id_comp]

/-- The incoming projector of transported data is actual componentwise conjugation. -/
lemma transport_boundaryProjector (u : K ≅ L) (i : ι) :
    (R.transport u).boundaryProjector i =
      u.inv.f i ≫ R.boundaryProjector i ≫ u.hom.f i := by
  have h := congrArg (fun t => u.inv.f i ≫ t)
    ((R.transportMorphism u).boundaryProjector_naturality i)
  simpa only [Category.assoc,
    ((HomologicalComplex.eval C c i).mapIso u).inv_hom_id_assoc] using h.symm

/-- The homology projector of transported data is actual componentwise conjugation. -/
lemma transport_homologyProjector (u : K ≅ L) (i : ι) :
    (R.transport u).homologyProjector i =
      u.inv.f i ≫ R.homologyProjector i ≫ u.hom.f i := by
  have h := congrArg (fun t => u.inv.f i ≫ t)
    ((R.transportMorphism u).homologyProjector_naturality i)
  simpa only [Category.assoc,
    ((HomologicalComplex.eval C c i).mapIso u).inv_hom_id_assoc] using h.symm

/-- The outgoing projector of transported data is actual componentwise conjugation. -/
lemma transport_outgoingProjector (u : K ≅ L) (i : ι) :
    (R.transport u).outgoingProjector i =
      u.inv.f i ≫ R.outgoingProjector i ≫ u.hom.f i := by
  have h := congrArg (fun t => u.inv.f i ≫ t)
    ((R.transportMorphism u).outgoingProjector_naturality i)
  simpa only [Category.assoc,
    ((HomologicalComplex.eval C c i).mapIso u).inv_hom_id_assoc] using h.symm

/-- Two isomorphism transports give the same incoming projector as their native composite. -/
lemma transport_comp_boundaryProjector (u : K ≅ L) (v : L ≅ T) (i : ι) :
    ((R.transport u).transport v).boundaryProjector i =
      (R.transport (u ≪≫ v)).boundaryProjector i := by
  rw [(R.transport u).transport_boundaryProjector, R.transport_boundaryProjector,
    R.transport_boundaryProjector]
  simp only [Iso.trans_hom, Iso.trans_inv, HomologicalComplex.comp_f, Category.assoc]

/-- Two isomorphism transports give the same homology projector as their native composite. -/
lemma transport_comp_homologyProjector (u : K ≅ L) (v : L ≅ T) (i : ι) :
    ((R.transport u).transport v).homologyProjector i =
      (R.transport (u ≪≫ v)).homologyProjector i := by
  rw [(R.transport u).transport_homologyProjector, R.transport_homologyProjector,
    R.transport_homologyProjector]
  simp only [Iso.trans_hom, Iso.trans_inv, HomologicalComplex.comp_f, Category.assoc]

/-- Two isomorphism transports give the same outgoing projector as their native composite. -/
lemma transport_comp_outgoingProjector (u : K ≅ L) (v : L ≅ T) (i : ι) :
    ((R.transport u).transport v).outgoingProjector i =
      (R.transport (u ≪≫ v)).outgoingProjector i := by
  rw [(R.transport u).transport_outgoingProjector, R.transport_outgoingProjector,
    R.transport_outgoingProjector]
  simp only [Iso.trans_hom, Iso.trans_inv, HomologicalComplex.comp_f, Category.assoc]

/-- The actual kernel chart of transported splittings retains the original boundary coordinates. -/
lemma transport_projectionKernelIso (u : K ≅ L) (i : ι) :
    (R.projectionKernelIso i).hom ≫ (R.transportMorphism u).projectionKernelMap i =
      ((R.transport u).projectionKernelIso i).hom := by
  simpa only [Morphism.complementMap, transportMorphism, biprod.map_id,
    Category.id_comp] using (R.transportMorphism u).projectionKernelIso_naturality i

/-- The actual cokernel chart of transported splittings retains the original
boundary coordinates. -/
lemma transport_sectionCokernelIso (u : K ≅ L) (i : ι) :
    (R.sectionCokernelIso i).hom ≫ (R.transportMorphism u).sectionCokernelMap i =
      ((R.transport u).sectionCokernelIso i).hom := by
  simpa only [Morphism.complementMap, transportMorphism, biprod.map_id,
    Category.id_comp] using (R.transportMorphism u).sectionCokernelIso_naturality i

/-- The transported chosen homology chart is compatible with the actual homology isomorphism. -/
lemma transport_homologyIso (u : K ≅ L) (i : ι) :
    homologyMap u.hom i ≫ ((R.transport u).mapHomologyIso (𝟭 C) i).hom =
      (R.mapHomologyIso (𝟭 C) i).hom := by
  simpa only [transportMorphism, Category.comp_id] using
    (R.transportMorphism u).homologyIso_naturality i

end HomologicalComplex.SplitCycleRows

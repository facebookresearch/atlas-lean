/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowsGoodTruncationNaturality
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Computed endpoint homology data for an actual split row

When the structural cycles inclusion is invertible, the original outgoing
differential is zero. The first supplied split quotient, transported through
that inclusion, is a cokernel of the actual incoming differential. The
native zero-outgoing homology-data constructor therefore computes homology
by the supplied H object. This applies to the good-truncated endpoint.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace HomologicalComplex.SplitCycleRows

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {K : ChainComplex C ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e) (i : ℤ)
  [IsIso (R.z i)]

/-- At an invertible structural cycle inclusion the outgoing boundary map is zero. -/
lemma endpoint_d_eq_zero : R.d i = 0 := by
  apply (cancel_epi (R.z i)).1
  rw [R.zd, Limits.comp_zero]

/-- At an invertible structural cycle inclusion the actual outgoing differential is zero. -/
lemma endpoint_differential_eq_zero : K.d i (e i) = 0 := by
  rw [R.differential_eq, R.endpoint_d_eq_zero i, Limits.zero_comp]

/-- The actual endpoint projection is the original supplied homology quotient. -/
def endpointHomologyProjection : K.X i ⟶ R.H i := inv (R.z i) ≫ R.p i

/-- The cycles inclusion followed by the actual endpoint projection is the supplied quotient. -/
@[reassoc (attr := simp)]
lemma z_endpointHomologyProjection : R.z i ≫ R.endpointHomologyProjection i = R.p i := by
  simp only [endpointHomologyProjection, ← Category.assoc,
    IsIso.hom_inv_id, Category.id_comp]

/-- The original supplied cycle retraction is the actual inverse at this endpoint. -/
lemma endpoint_splitting₂_r : (R.splitting₂ i).r = inv (R.z i) := by
  apply (cancel_epi (R.z i)).1
  rw [(R.splitting₂ i).f_r, IsIso.hom_inv_id]

/-- The endpoint projection is the original split homology projection component. -/
lemma endpointHomologyProjection_eq :
    R.endpointHomologyProjection i = R.homologyProjection.f i := by
  dsimp only [endpointHomologyProjection, homologyProjection]
  rw [R.endpoint_splitting₂_r]

/-- The actual incoming differential is killed by the computed endpoint projection. -/
lemma incoming_endpointHomologyProjection :
    (K.sc i).f ≫ R.endpointHomologyProjection i = 0 := by
  obtain ⟨j, rfl⟩ := e.surjective i
  change K.d ((ComplexShape.down ℤ).prev (e j)) (e j) ≫
    R.endpointHomologyProjection (e j) = 0
  have hj : (ComplexShape.down ℤ).prev (e j) = j :=
    ComplexShape.prev_eq' (ComplexShape.down ℤ) ((R.rel_iff j (e j)).mpr rfl)
  rw [hj, R.differential_eq]
  simp only [endpointHomologyProjection, Category.assoc,
    IsIso.hom_inv_id_assoc]
  rw [R.bp, Limits.comp_zero]

/-- The computed endpoint projection forms a cokernel cofork of the actual incoming map. -/
def endpointCofork : CokernelCofork (K.sc i).f :=
  CokernelCofork.ofπ (R.endpointHomologyProjection i)
    (R.incoming_endpointHomologyProjection i)

/-- The actual predecessor factorization transports the supplied first split cokernel. -/
def endpointCoforkIsColimitAt (j : ℤ) (hj : e j = i) :
    IsColimit (R.endpointCofork i) := by
  subst i
  letI : Epi (R.d j) := (R.splitting₂ j).epi_g
  have hp : (ComplexShape.down ℤ).prev (e j) = j :=
    ComplexShape.prev_eq' (ComplexShape.down ℤ) ((R.rel_iff j (e j)).mpr rfl)
  exact CokernelCofork.isColimitOfIsColimitOfIff
    (R.splitting₁ (e j)).gIsCokernel (K.sc (e j)).f (asIso (R.z (e j))).symm (by
      intro W x
      change R.b (e j) ≫ x = 0 ↔
        K.d ((ComplexShape.down ℤ).prev (e j)) (e j) ≫ inv (R.z (e j)) ≫ x = 0
      rw [hp, R.differential_eq]
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      constructor
      · intro hx
        rw [hx, Limits.comp_zero]
      · intro hx
        apply (cancel_epi (R.d j)).1
        simpa only [Limits.comp_zero, Category.assoc] using hx)

/-- The supplied first split quotient is a cokernel of the actual incoming differential. -/
def endpointCoforkIsColimit : IsColimit (R.endpointCofork i) :=
  R.endpointCoforkIsColimitAt i (e.symm i) (e.apply_symm_apply i)

/-- The short-complex outgoing map is zero at the actual endpoint. -/
lemma endpoint_sc_g_eq_zero : (K.sc i).g = 0 := by
  change K.d i ((ComplexShape.down ℤ).next i) = 0
  have hn : (ComplexShape.down ℤ).next i = e i := by
    rw [ChainComplex.next, R.downEquiv_apply]
  rw [hn, R.endpoint_differential_eq_zero]

/-- Native zero-outgoing homology data computes the endpoint by the supplied H object. -/
def endpointHomologyData : (K.sc i).HomologyData :=
  ShortComplex.HomologyData.ofIsColimitCokernelCofork (K.sc i)
    (R.endpoint_sc_g_eq_zero i) (R.endpointCofork i) (R.endpointCoforkIsColimit i)

/-- The computed native right-homology chart takes the structural quotient to H. -/
@[reassoc]
lemma endpointHomologyData_π :
    K.homologyπ i ≫ (R.endpointHomologyData i).right.homologyIso.hom =
      K.iCycles i ≫ R.endpointHomologyProjection i := by
  let h := (R.endpointHomologyData i).right
  have hι : h.homologyIso.hom = (K.sc i).homologyι ≫ h.opcyclesIso.hom := by
    simpa only [ShortComplex.HomologyData.ofIsColimitCokernelCofork,
      ShortComplex.RightHomologyData.ofIsColimitCokernelCofork,
      Category.comp_id] using h.homologyIso_hom_comp_ι
  rw [hι, ← Category.assoc, HomologicalComplex.homology_π_ι, Category.assoc,
    h.pOpcycles_comp_opcyclesIso_hom]

variable (G : C ⥤ D) [G.Additive]

/-- The mapped endpoint still has its actual invertible structural cycle inclusion. -/
instance endpoint_mapped_z_isIso : IsIso ((R.map G).z i) := by
  change IsIso (G.map (R.z i))
  infer_instance

/-- The existing mapped split homology comparison equals the computed native endpoint chart. -/
lemma mapHomologyIso_eq_endpointHomologyData :
    R.mapHomologyIso G i = ((R.map G).endpointHomologyData i).right.homologyIso := by
  apply Iso.ext
  let M := (G.mapHomologicalComplex (ComplexShape.down ℤ)).obj K
  apply (cancel_epi (R.mappedCycleLift G i ≫ M.homologyπ i)).1
  rw [R.mappedCycleLift_π_mapHomologyIso]
  rw [Category.assoc, (R.map G).endpointHomologyData_π i,
    ← Category.assoc, R.mappedCycleLift_i]
  change G.map (R.p i) = G.map (R.z i) ≫
    (inv (G.map (R.z i)) ≫ G.map (R.p i))
  simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

end HomologicalComplex.SplitCycleRows

namespace HomologicalComplex.SplitCycleRows

universe u v

open HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K : ChainComplex Cᵒᵖ ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e) (n : ℤ)

/-- The computed native endpoint projection retains the original supplied first quotient. -/
@[reassoc]
lemma goodTrunc_endpointHomologyProjection :
    (R.goodTruncGE n).endpointHomologyProjection n ≫
        R.goodTruncHomologyInclusion n n = (R.goodTruncAtIso n).hom ≫ R.p n := by
  apply (cancel_epi ((R.goodTruncGE n).z n)).1
  rw [← Category.assoc, (R.goodTruncGE n).z_endpointHomologyProjection,
    R.goodTrunc_p_homologyInclusion, Category.assoc, R.goodTrunc_z_at_chart]
  rw [goodTruncCycleInclusion, retainedFamilyι_of_le R.Z n n (le_refl n)]

end HomologicalComplex.SplitCycleRows

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.Morphism
public import MathlibExt.Algebra.Homology.SplitCycleRows.Kernel
public import MathlibExt.Algebra.Homology.SplitCycleRows.Cokernel

/-!
# Computational naturality of the actual kernel and cokernel charts

Structural split-cycle morphisms induce the native kernel and cokernel
maps. Under the constructed charts these are exactly the two boundary
maps on the binary biproduct, with no invertibility premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows.Morphism

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {e : ι ≃ ι}
  {K L : HomologicalComplex C c} {R : SplitCycleRows K e} {S : SplitCycleRows L e}
  {f : K ⟶ L} (m : Morphism R S f)

/-- The actual two-coordinate boundary map of a structural morphism. -/
def complementMap (i : ι) : R.boundaryComplement i ⟶ S.boundaryComplement i :=
  biprod.map (m.Bmap i) (m.Bmap (e i))

/-- The boundary inclusion square is computed from the two original structural maps. -/
@[reassoc]
lemma complementInclusion_naturality (i : ι) :
    R.complementInclusion i ≫ f.f i = m.complementMap i ≫ S.complementInclusion i := by
  apply biprod.hom_ext'
  · simp only [complementMap, complementInclusion, Category.assoc,
      biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]
    rw [m.z_naturality, m.b_naturality_assoc]
  · simp only [complementMap, complementInclusion, Category.assoc,
      biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc]
    exact m.s₂_naturality i

/-- The boundary projection square is computed from the given retraction and differential maps. -/
lemma complementProjection_naturality (i : ι) :
    R.complementProjection i ≫ m.complementMap i = f.f i ≫ S.complementProjection i := by
  apply biprod.hom_ext
  · simp only [complementMap, complementProjection, Category.assoc,
      biprod.map_fst, biprod.lift_fst]
    rw [m.r₁_naturality, m.r₂_naturality_assoc]
  · simp only [complementMap, complementProjection, Category.assoc,
      biprod.map_snd, biprod.lift_snd]
    exact m.d_naturality i

/-- The native kernel map of the actual homology-projection square. -/
def projectionKernelMap (i : ι) :
    kernel (R.homologyProjection.f i) ⟶ kernel (S.homologyProjection.f i) :=
  kernel.map _ _ (f.f i) (m.Hmap i) (m.homologyProjection_naturality i)

/-- The native kernel map keeps its actual inclusion square. -/
@[reassoc]
lemma projectionKernelMap_ι (i : ι) :
    m.projectionKernelMap i ≫ kernel.ι (S.homologyProjection.f i) =
      kernel.ι (R.homologyProjection.f i) ≫ f.f i :=
  kernel.map_ι _ _ _ _ _

/-- The constructed kernel chart turns the native kernel map into the two boundary maps. -/
lemma projectionKernelIso_naturality (i : ι) :
    (R.projectionKernelIso i).hom ≫ m.projectionKernelMap i =
      m.complementMap i ≫ (S.projectionKernelIso i).hom := by
  apply (cancel_mono (kernel.ι (S.homologyProjection.f i))).1
  simp only [Category.assoc, m.projectionKernelMap_ι,
    R.projectionKernelIso_hom_ι_assoc, S.projectionKernelIso_hom_ι]
  exact m.complementInclusion_naturality i

/-- The inverse actual kernel charts have the same computed two-coordinate map. -/
lemma projectionKernelIso_inv_naturality (i : ι) :
    (R.projectionKernelIso i).inv ≫ m.complementMap i =
      m.projectionKernelMap i ≫ (S.projectionKernelIso i).inv := by
  apply (cancel_mono (S.projectionKernelIso i).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← m.projectionKernelIso_naturality]
  simp only [Iso.inv_hom_id_assoc]

/-- The native cokernel map of the actual representative-section square. -/
def sectionCokernelMap (i : ι) :
    cokernel (R.homologySection.f i) ⟶ cokernel (S.homologySection.f i) :=
  cokernel.map _ _ (m.Hmap i) (f.f i) (m.homologySection_naturality i)

/-- The native cokernel map keeps its actual quotient square. -/
@[reassoc]
lemma π_sectionCokernelMap (i : ι) :
    cokernel.π (R.homologySection.f i) ≫ m.sectionCokernelMap i =
      f.f i ≫ cokernel.π (S.homologySection.f i) :=
  cokernel.π_map _ _ _ _ _

/-- The constructed cokernel chart turns the native map into the two original boundary maps. -/
lemma sectionCokernelIso_naturality (i : ι) :
    (R.sectionCokernelIso i).hom ≫ m.sectionCokernelMap i =
      m.complementMap i ≫ (S.sectionCokernelIso i).hom := by
  simp only [R.sectionCokernelIso_hom, S.sectionCokernelIso_hom, Category.assoc,
    m.π_sectionCokernelMap, m.complementInclusion_naturality_assoc]

/-- The inverse native cokernel charts retain the same computed boundary map. -/
lemma sectionCokernelIso_inv_naturality (i : ι) :
    (R.sectionCokernelIso i).inv ≫ m.complementMap i =
      m.sectionCokernelMap i ≫ (S.sectionCokernelIso i).inv := by
  apply (cancel_mono (S.sectionCokernelIso i).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← m.sectionCokernelIso_naturality]
  simp only [Iso.inv_hom_id_assoc]

end HomologicalComplex.SplitCycleRows.Morphism

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFPresentedSections
import Mathlib.Algebra.Category.MonCat.Adjunctions

/-!
# Trivial kernel of the inverse-image charts

When the distinguished section is invertible, a test with a framed presentation
factors through the basic open of its source coordinate. On that open the source
label is trivial. Such presentations exist étale locally on the target chart.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

open Neighborhood LineSectionScalars

variable {X T Y Z R : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}
  {b : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left} {q : Z ⟶ V.left}

omit [HasInverseImage f] in
private theorem label_ext {B : MonoidSheaf T} {x y : Label B V}
    (h : ∀ v : V.left, ∃ (W : T.Etale) (i : W ⟶ V), v ∈ Set.range i.left ∧
      B.obj.map i.op x = B.obj.map i.op y) : x = y := by
  choose W i hi he using h
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff i).mpr
    (Set.eq_univ_of_forall fun v => Set.mem_iUnion.mpr ⟨v, hi v⟩)
  let adj := Adjunction.ofIsRightAdjoint (forget CommMonCat.{u})
  let E := adj.homEquiv PUnit.{u+1} (B.obj.obj (op V))
  let u (x : Label B V) : PUnit.{u+1} ⟶ (forget CommMonCat).obj (B.obj.obj (op V)) :=
    TypeCat.ofHom fun _ => x
  have e : E.symm (u x) = E.symm (u y) := by
    apply B.property.hom_ext_ofArrows i hc
    intro v
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right,
      show adj.homEquiv _ _ (E.symm (u x)) = u x from E.apply_symm_apply _,
      show adj.homEquiv _ _ (E.symm (u y)) = u y from E.apply_symm_apply _]
    ext x
    exact he v
  exact ConcreteCategory.congr_hom (E.symm.injective e) PUnit.unit

omit [HasInverseImage f] in
private theorem trivial_of_frame {U : X.Etale} {a : Label A U}
    (h : IsFrameOn (value ((D.chart U).sectionMap a)) ⊤) : a = 1 := by
  let φ := (D.chart U).sectionMap a
  have he : fromTop _ (value φ) = φ := value_injective (value_fromTop _)
  have hi : IsIso φ := he ▸ h.isIso_fromTop
  exact (D.chart U).trivial_kernel a ⟨(asIso φ).symm, IsIso.hom_inv_id φ⟩

omit [HasInverseImage f] in
private theorem Framed.related_one {r : Y ⟶ X} (s : D.Framed r) (h : IsUnit s.weight) :
    s.toRepresentative.Related ⟨s.chart, 1⟩ := by
  let U := s.chart.1
  let B := U.left.basicOpen s.coord
  let W := Scheme.Etale.mk (B.ι ≫ U.hom)
  let i : W ⟶ U := MorphismProperty.Over.homMk B.ι rfl
  have hd : Set.range s.chart.base ⊆ Set.range B.ι := by
    rw [B.range_ι]
    rintro _ ⟨y, rfl⟩
    change y ∈ s.chart.base ⁻¹ᵁ U.left.basicOpen s.coord
    unfold weight at h
    rw [Scheme.preimage_basicOpen_top, Y.basicOpen_of_isUnit h]
    trivial
  let l := IsOpenImmersion.lift B.ι s.chart.base hd
  have hl : l ≫ B.ι = s.chart.base := IsOpenImmersion.lift_fac _ _ _
  let P := ofMap (U := W) l (show l ≫ B.ι ≫ U.hom = r by
    rw [← Category.assoc, hl]; exact over s.chart)
  let j : P ⟶ s.chart := arrow r i hl
  have hu : IsUnit (B.ι.appTop s.coord) := by
    let m := U.left.presheaf.map (homOfLE (B.ι_image_le ⊤)).op
    have hx := (U.left.toRingedSpace.isUnit_res_basicOpen s.coord).map m.hom
    rw [Scheme.Opens.ι_appTop]
    change IsUnit (m (U.left.presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op s.coord)) at hx
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hx
    exact hx
  refine ⟨P, j, j, ?_⟩
  change A.obj.map i.op s.label = A.obj.map i.op 1
  rw [map_one]
  apply trivial_of_frame (D := D)
  rw [← D.move_section i rfl, ← s.coord_spec, move_smul]
  apply isFrameOn_of_unit_smul hu.unit⁻¹.isUnit
  change IsFrameOn (↑hu.unit⁻¹ • (↑hu.unit • D.move i rfl s.vec)) ⊤
  rw [← mul_smul, inv_mul_cancel, one_smul]
  exact D.move_frame i rfl s.frame

/-- Given a framed presentation on a test, if the section trivializes the line, the
target label restricts to one on an étale neighborhood of the image of each test point. -/
private theorem Basis.one_neighborhood (s : D.Basis f b p) (y : Y) [IsIso (D.inverseSection f b)] :
    ∃ (W : T.Etale) (i : W ⟶ V), p y ∈ Set.range i.left ∧
      ((monoidPullback f).obj A).obj.map i.op b = ((monoidPullback f).obj A).obj.map i.op 1 := by
  have he := (s.src.related_one s.isUnit_weight).image f (p ≫ V.hom)
  have h := s.valid
  unfold Presents Above at h
  obtain ⟨W, i, j, k⟩ := h.symm.trans he
  refine ⟨W.1, i.1, ⟨W.base y, ?_⟩, ?_⟩
  · exact congrArg (fun g : Y ⟶ V.left => g y) (Neighborhood.fac i)
  · rw [map_one]
    change ((monoidPullback f).obj A).obj.map i.1.op b =
      ((monoidPullback f).obj A).obj.map j.1.op (generator f A s.src.chart.1 1) at k
    rwa [map_one, map_one] at k

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If the inverse-image line at `b` admits an
isomorphism to the structure module taking the distinguished section morphism to the identity,
then `b = 1`. -/
theorem inverse_trivial_kernel (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V)
    (h : ∃ e : D.inverseLine f b ≅ CoherentCurveLinearSeries.structureModule V.left,
      D.inverseSection f b ≫ e.hom = 𝟙 _) : b = 1 := by
  obtain ⟨e, he⟩ := h
  have : IsIso (D.inverseSection f b) := IsIso.of_isIso_fac_right he
  apply label_ext
  intro v
  obtain ⟨Y, p, _, ⟨y, hy⟩, s, hs⟩ := D.local_presentation f b (𝟙 V.left) v
  let t : D.Basis f b (p ≫ 𝟙 V.left) := ⟨s, hs⟩
  exact hy ▸ t.one_neighborhood y

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

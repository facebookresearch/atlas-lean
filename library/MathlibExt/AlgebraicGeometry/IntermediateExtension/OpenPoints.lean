/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import MathlibExt.AlgebraicGeometry.PerverseSheaves
import MathlibExt.AlgebraicGeometry.AnalyticRealization

/-!
# Open immersions on complex points

A scheme open pulls back to an analytic open. In the other direction a regular function
on an open in the source of an open immersion comes from a section on its image.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntermediateExtension

open CategoryTheory
open _root_.AlgebraicGeometry ComplexAnalytification PerverseSheaves

variable {U X : ComplexScheme}

/-- The analytic space of a complex variety is T₁, since `pointEquivClosedPoint`
identifies its points with closed scheme points and
`AnalyticRealization.pointMap` is continuous. -/
instance t1Space (X : ComplexScheme) [IsComplexVariety X] : T1Space (space X) := by
  change T1Space (ComplexPoints X.hom)
  have hs : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  let e := pointEquivClosedPoint (K := ℂ) X.hom
  have he (p : ComplexPoints X.hom) : (e p).val = p.schemePoint :=
    congrArg p.hom.base (hs.elim _ _)
  constructor
  intro p
  have h : IsClosed {p.schemePoint} := he p ▸ (e p).property
  have hi : Function.Injective (ComplexPoints.schemePoint (y := X.hom)) := by
    intro q r hqr
    exact e.injective (Subtype.ext ((he q).trans (hqr.trans (he r).symm)))
  have ha : ComplexPoints.schemePoint ⁻¹' {p.schemePoint} = {p} :=
    Set.ext fun _ => hi.eq_iff
  rw [← ha]
  exact h.preimage (AnalyticRealization.pointMap X).hom.continuous

variable (j : U ⟶ X) [IsOpenImmersion j.left]

private lemma openRange :
    IsOpen (Set.range (ComplexPoints.map j.left j.w)) := by
  have he : Set.range (ComplexPoints.map j.left j.w) =
      {p : ComplexPoints X.hom | p.Mem j.left.opensRange} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact (ComplexPoints.schemePoint_mem_iff _ _).mp ⟨q.schemePoint, rfl⟩
    · intro hp
      have hr : Set.range p.hom ⊆ Set.range j.left := by
        rintro _ ⟨x, rfl⟩
        exact (ComplexPoints.mem_iff x).mp hp
      let l := IsOpenImmersion.lift j.left p.hom hr
      have hl : l ≫ j.left = p.hom := IsOpenImmersion.lift_fac _ _ _
      have hw : l ≫ U.hom = 𝟙 _ := by rw [← j.w, ← Category.assoc, hl, p.hom_comp]
      exact ⟨⟨l, hw⟩, ComplexPoints.ext hl⟩
  rw [he]
  exact ComplexPoints.isOpen_setOf_mem _

private lemma imageBasic (W : U.left.Opens) (g : Γ(U.left, W)) (V : Set ℂ) (hV : IsOpen V) :
    IsOpen (ComplexPoints.map j.left j.w '' ComplexPoints.basicSet W g V) := by
  obtain ⟨B, hB, rfl⟩ : ∃ B : X.left.Opens, B ≤ j.left.opensRange ∧ j.left ⁻¹ᵁ B = W :=
    ⟨j.left ''ᵁ W, j.left.image_le_opensRange W, j.left.preimage_image_eq W⟩
  have := j.left.isIso_app B hB
  obtain ⟨f, rfl⟩ := (ConcreteCategory.bijective_of_isIso (j.left.app B)).surjective g
  have he : ComplexPoints.basicSet (j.left ⁻¹ᵁ B) (j.left.app B f) V =
      ComplexPoints.map j.left j.w ⁻¹' ComplexPoints.basicSet B f V := by
    ext p
    exact ⟨fun ⟨hp, a⟩ => ⟨hp, (ComplexPoints.eval_map_point j.left j.w f p hp).symm ▸ a⟩,
      fun ⟨hp, a⟩ => ⟨hp, (ComplexPoints.eval_map_point j.left j.w f p hp) ▸ a⟩⟩
  rw [he, Set.image_preimage_eq_range_inter]
  exact (openRange j).inter (ComplexPoints.isOpen_basicSet B f hV)

/-- An open immersion of schemes over the complex numbers induces an open embedding
on complex points with the analytic topology. -/
theorem openEmbedding : Topology.IsOpenEmbedding (spaceMap j) := by
  have hi : Function.Injective (ComplexPoints.map j.left j.w) := by
    intro p q h
    exact ComplexPoints.ext ((cancel_mono j.left).mp (congrArg ComplexPoints.hom h))
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (ComplexPoints.continuous_map j.left j.w) hi ?_
  intro s hs
  change TopologicalSpace.GenerateOpen (ComplexPoints.basicSets U.hom) s at hs
  induction hs with
  | basic s h =>
    obtain ⟨W, g, V, hV, rfl⟩ := h
    exact imageBasic j W g V hV
  | univ => rw [Set.image_univ]; exact openRange j
  | inter s t _ _ h₁ h₂ =>
    rw [Set.image_inter (show Function.Injective (spaceMap j) from hi)]
    exact h₁.inter h₂
  | sUnion S _ ih =>
    rw [Set.image_sUnion]
    apply isOpen_sUnion
    rintro _ ⟨s, hs, rfl⟩
    exact ih s hs

end MathlibExt.AlgebraicGeometry.IntermediateExtension

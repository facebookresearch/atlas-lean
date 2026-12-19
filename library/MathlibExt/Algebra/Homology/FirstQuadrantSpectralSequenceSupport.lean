/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact
public import MathlibExt.Algebra.Homology.SpectralSequence.IncreasingHomologicalCore
public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltration
public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationFiniteComparison
public import MathlibExt.Algebra.Homology.PartialTotalHasSpectralSequence
public import MathlibExt.Algebra.Homology.PartialTotalNegativeVanishing

/-!
# Complete-filtration stage comparisons and relative vanishing

For a first-quadrant bicomplex in a preadditive category with a zero object
and finite coproducts, every complete-filtration transition is monic. Once
an integer cut contains a total degree, its total inclusion is invertible
in that degree; transition and cochain component isomorphisms follow.

In an abelian category, a stage map which is epic in a cochain degree has
zero relative cone homology in that degree. The boundary vanishings and
spectral-sequence instance are supplied by the public partial-total APIs.
Object and morphism universes remain independent.
-/

@[expose] public section

open CategoryTheory Limits
open scoped ZeroObject

attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

noncomputable section

universe v u

namespace HomologicalComplex₂

section PreadditiveStages

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

noncomputable instance horizontalCompleteFilteredTotalMap_mono
    {i j : EInt} (h : i ≤ j) :
    Mono (K.partialTotalEIntFiltration.map (homOfLE h)) :=
  mono_of_mono_fac (partialTotalEIntFiltration_map_comp_ι K h)

/-- For a nonnegative homological bicomplex K in a preadditive
category with a zero object and finite coproducts, a∈ℤ with a≥0
and t∈ℕ with t≤a.toNat, the stage inclusion
F_a → Tot(K) is an isomorphism in degree t.
Every total bidegree in that degree has horizontal coordinate at most a. -/
theorem partialTotalEIntFiltrationι_f_isIso_of_nonneg
    (a : ℤ) (ha : 0 ≤ a) (t : ℕ) (ht : t ≤ a.toNat) :
    IsIso ((partialTotalEIntFiltrationι K (a : EInt)).f t) := by
  have hfinite : IsIso ((partialTotalι K a.toNat).f t) :=
    (partialTotalXIsoOfLE K a.toNat t ht).isIso_hom
  have hι := HomologicalComplex.congr_hom
    (horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal K a ha) t
  simp only [HomologicalComplex.comp_f] at hι
  rw [← hι]
  let _ := hfinite
  infer_instance

omit [HasZeroObject C] in
/-- For a nonnegative homological bicomplex K in a preadditive
category with a zero object and finite coproducts, i≤j in EInt and t∈ℕ, if both degree-t inclusions
F_i → Tot(K) and F_j → Tot(K) are isomorphisms, then the
degree-t transition F_i → F_j is an isomorphism.
The transition commutes with the two total inclusions. -/
theorem horizontalCompleteFilteredTotalMap_f_isIso_of_toTotal
    {i j : EInt} (h : i ≤ j) (t : ℕ)
    [hi : IsIso ((partialTotalEIntFiltrationι K i).f t)]
    [hj : IsIso ((partialTotalEIntFiltrationι K j).f t)] :
    IsIso ((K.partialTotalEIntFiltration.map (homOfLE h)).f t) := by
  have hcomp : IsIso ((K.partialTotalEIntFiltration.map (homOfLE h)).f t ≫
      (partialTotalEIntFiltrationι K j).f t) := by
    rw [← HomologicalComplex.comp_f,
      partialTotalEIntFiltration_map_comp_ι]
    infer_instance
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    ((K.partialTotalEIntFiltration.map (homOfLE h)).f t)
    ((partialTotalEIntFiltrationι K j).f t) hj hcomp

/-- For a nonnegative homological bicomplex K in a preadditive
category with a zero object and finite coproducts, if the degree-t component of F_i → F_j is an
isomorphism, then its extended cochain component in degree −t
is an isomorphism. Here i≤j in EInt and t∈ℕ. -/
theorem horizontalCompleteFiltrationCochainDiagram_map_f_isIso
    {i j : EInt} (h : i ≤ j) (t : ℕ)
    [hmap : IsIso ((K.partialTotalEIntFiltration.map (homOfLE h)).f t)] :
    IsIso (((horizontalCompleteFiltrationCochainDiagram K).map
      (homOfLE h)).f (-(t : ℤ))) := by
  change IsIso ((HomologicalComplex.extendMap
    (K.partialTotalEIntFiltration.map (homOfLE h))
      ComplexShape.embeddingDownNat).f (-(t : ℤ)))
  rw [HomologicalComplex.extendMap_f _ _
    (i := t) (i' := -(t : ℤ)) (by simp)]
  infer_instance

noncomputable instance horizontalCompleteFiltrationCochainDiagram_map_mono
    {i j : EInt} (h : i ≤ j) :
    Mono ((horizontalCompleteFiltrationCochainDiagram K).map (homOfLE h)) := by
  change Mono (HomologicalComplex.extendMap
    (K.partialTotalEIntFiltration.map (homOfLE h)) ComplexShape.embeddingDownNat)
  refine { right_cancellation := ?_ }
  intro X g k hEq
  have hRestriction : ComplexShape.embeddingDownNat.homRestrict g =
      ComplexShape.embeddingDownNat.homRestrict k := by
    apply (cancel_mono (K.partialTotalEIntFiltration.map (homOfLE h))).1
    simpa only [ComplexShape.Embedding.homRestrict_comp_extendMap] using
      congrArg (fun φ => ComplexShape.embeddingDownNat.homRestrict φ) hEq
  have hLift :
      ComplexShape.embeddingDownNat.liftExtend
          (ComplexShape.embeddingDownNat.homRestrict g)
          (ComplexShape.embeddingDownNat.homRestrict_hasLift g) =
        ComplexShape.embeddingDownNat.liftExtend
          (ComplexShape.embeddingDownNat.homRestrict k)
          (ComplexShape.embeddingDownNat.homRestrict_hasLift k) := by
    congr 1
  simpa only [ComplexShape.Embedding.liftExtend_homRestrict] using hLift

end PreadditiveStages

section AbelianConeHomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

private theorem mappingCone_homology_isZero_of_epi_f
    {F G : CochainComplex C ℤ} (f : F ⟶ G) [hfMono : Mono f]
    (n : ℤ) [hfEpi : Epi (f.f n)] :
    IsZero ((CochainComplex.mappingCone f).homology n) := by
  let S : ShortComplex (CochainComplex C ℤ) :=
    ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  let g := CochainComplex.mappingCone.descShortComplex S
  have hgq : QuasiIso g :=
    CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have hcokX : IsZero ((cokernel f).X n) :=
    IsZero.of_iso (isZero_cokernel_of_epi (f.f n))
      (PreservesCokernel.iso (HomologicalComplex.eval C
        (ComplexShape.up ℤ) n) f)
  have hcokH : IsZero ((cokernel f).homology n) :=
    (HomologicalComplex.ExactAt.of_isZero hcokX).isZero_homology
  have hgAt : QuasiIsoAt g n := hgq.quasiIsoAt n
  have hgIso : IsIso (HomologicalComplex.homologyMap g n) :=
    (quasiIsoAt_iff_isIso_homologyMap g n).mp hgAt
  exact IsZero.of_iso hcokH
    (@asIso _ _ _ _ (HomologicalComplex.homologyMap g n) hgIso)

/-- For a nonnegative homological bicomplex K in an abelian
category and i≤j in EInt, if the extended cochain map F_i → F_j
is epic in degree n∈ℤ, then
H^n(Cone(F_i → F_j)) is a zero object.
The complete-filtration map is monic as a cochain map. -/
theorem horizontalCompleteFiltrationSpectralObject_H_isZero_of_epi_f
    {i j : EInt} (h : i ≤ j) (n : ℤ)
    [hfEpi : Epi (((horizontalCompleteFiltrationCochainDiagram K).map
      (homOfLE h)).f n)] :
    IsZero (((partialTotalSpectralObject K).H n).obj
      (ComposableArrows.mk₁ (homOfLE h))) := by
  let f := (horizontalCompleteFiltrationCochainDiagram K).map (homOfLE h)
  let M := CochainComplex.mappingCone f
  have hMH : IsZero (M.homology n) :=
    mappingCone_homology_isZero_of_epi_f f n
  change IsZero ((HomotopyCategory.homologyFunctor C
    (ComplexShape.up ℤ) n).obj
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj M))
  exact ((HomotopyCategory.homologyFunctorFactors C
    (ComplexShape.up ℤ) n).app M).isZero_iff.mpr hMH

end AbelianConeHomology

end HomologicalComplex₂

end

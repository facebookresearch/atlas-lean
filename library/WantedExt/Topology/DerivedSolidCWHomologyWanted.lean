/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Derived solidification of free CW complexes (light condensed mathematics)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.CondensedMathematics.DerivedSolidCWHomology` — derived_solidification_free_CW_homology (manifest `manifests/problems/derived_solidification_free_CW_homology.toml`, rev 1, submitter Dagur Asgeirsson, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Topology.DerivedSolidCWHomologyWanted` namespace. Mathematical
statements are unchanged. Source: https://github.com/dagurtomas/LeanCondensed (LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics, https://arxiv.org/pdf/2605.03658
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Topology.LightSolidification

@[expose] public section

namespace MathlibExt.Topology.DerivedSolidCWHomologyWanted
/-!
# Derived solidification of free CW complexes

This challenge is extracted from the LeanCondensed project
<https://github.com/dagurtomas/LeanCondensed>, which develops the theory of light condensed
mathematics of Clausen–Scholze in Lean.  The target statement is the comparison theorem for a CW
complex `X`: the homology of the derived solidification of the free light condensed abelian group
on `X` is integral singular homology.

`MathlibExt.Topology.LightSolidification` constructs the solidification functor and its
adjunction to the inclusion of solid objects, and proves its additivity. Here we show that the
full subcategory is abelian and the inclusion is exact, so it induces a functor on derived
categories.

The remaining targets are:

* `derivedSolidification` — the derived solidification functor
  `DerivedCategory LightCondAb ⥤ DerivedCategory Solid`;
* `derivedSolidificationCounit` — the comparison map exhibiting `derivedSolidification` as a
  functor under degreewise solidification;
* `derivedSolidification_isLeftDerivedFunctor` — `derivedSolidification` is the total left
  derived functor of degreewise solidification;
* `derivedSolidificationAdjunction` — derived solidification is left adjoint to the derived
  inclusion;
* `derivedSolidificationFreeCWFunctor` — the functor on CW complexes whose values are the derived
  inclusion of the derived solidification of the free light condensed abelian group;
* `derivedSolidificationFreeCWFunctorSpec` — an isomorphism identifying
  `derivedSolidificationFreeCWFunctor` with the expected composite functor;
* `derivedSolidification_free_CW_derivedNatIso` — naturally in a CW complex `X`, the derived
  inclusion of the derived solidification of `ℤ[X]` is isomorphic in the derived category of light
  condensed abelian groups to the integral singular chain complex of `X`, viewed as a complex of
  discrete light condensed abelian groups with homological degree `n` placed in cohomological
  degree `-n`, this is the main challenge;
* `derivedSolidification_free_CW_homologyIso` — for a CW complex `X`, the homology of the derived
  solidification of `ℤ[X]` is integral singular homology (the derived category is cohomologically
  indexed, so the `n`-th singular homology group appears in degree `-n`);
* `derivedSolidification_free_CW_homology` — the theorem form of the previous isomorphism;
* `derivedSolidification_free_CW_derivedIso` — the pointwise component of the previous natural
  isomorphism (helper hole replacing the original concrete definition, whose body used the holes
  above);
* `derivedSolidification_free_CW_derivedIso_eq` — identifies that component with the composite
  of `derivedSolidificationFreeCWFunctorSpec` and `derivedSolidification_free_CW_derivedNatIso`.

The remaining targets must be filled compatibly: the derived functor property pins down
`derivedSolidification` up to natural isomorphism, so the final derived
comparison theorem and its pointwise homology form have their intended mathematical content.

Note that the LeanCondensed project contains significant progress towards some of the earlier holes
in this challenge.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open _root_.LightProfinite OnePoint _root_.LightCondensed

noncomputable section

namespace LightCondensed

namespace Solid

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Solid objects are closed under limits, because internal homs out of a fixed object preserve
limits in the second variable. -/
instance (J : Type) [SmallCategory J] : isSolid.IsClosedUnderLimitsOfShape J := by
  have : PreservesLimitsOfSize.{0, 0} (ihom P) :=
    (ihom.adjunction P).rightAdjoint_preservesLimits
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk
  intro A ⟨⟨F, π, hl⟩, h⟩
  let hl' := isLimitOfPreserves (ihom P) hl
  let α := F.whiskerLeft <| MonoidalClosed.pre oneMinusShift
  have : IsIso α := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro j
    exact h j
  let c := (Cone.postcompose α).obj ((ihom P).mapCone ⟨A, π⟩)
  have : hl'.lift c = (MonoidalClosed.pre oneMinusShift).app A := by
    apply hl'.hom_ext
    intro j
    change _ ≫ ((ihom P).mapCone ⟨A, π⟩).π.app _ = _
    simp only [Functor.comp_obj, Functor.const_obj_obj, IsLimit.fac]
    simp only [Functor.mapCone_pt, Functor.mapCone_π_app]
    simp only [MonoidalClosed.pre, Cone.postcompose_obj_pt, Functor.mapCone_pt,
      Cone.postcompose_obj_π, NatTrans.comp_app, Functor.const_obj_obj, Functor.comp_obj,
      Functor.mapCone_π_app, Functor.whiskerLeft_app, conjugateEquiv_apply_app,
      curriedTensor_obj_obj, ihom.ihom_adjunction_unit, curriedTensor_map_app,
      ihom.ihom_adjunction_counit, ← Functor.map_comp, ihom.coev_naturality_assoc, Category.assoc,
      ← ihom.ev_naturality, Functor.id_obj, c, α]
    rw [← whisker_exchange_assoc]
  rw [isSolid, ← this, ← IsLimit.nonempty_isLimit_iff_isIso_lift]
  exact ⟨(IsLimit.postcomposeHomEquiv (asIso α) _).symm hl'⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Solid objects are closed under colimits of any shape for which internal homs out of `P`
preserve colimits. -/
instance (J : Type) [SmallCategory J] [PreservesColimitsOfShape J (ihom P)] :
    isSolid.IsClosedUnderColimitsOfShape J := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk
  intro A ⟨⟨F, ι, hc⟩, h⟩
  let hc' := isColimitOfPreserves (ihom P) hc
  let α := F.whiskerLeft <| MonoidalClosed.pre oneMinusShift
  have : IsIso α := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro j
    exact h j
  let c := (Cocone.precompose α).obj ((ihom P).mapCocone ⟨A, ι⟩)
  have hdesc : hc'.desc c = (MonoidalClosed.pre oneMinusShift).app A := by
    apply hc'.hom_ext
    intro j
    simp only [IsColimit.fac]
    simp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app]
    simp only [MonoidalClosed.pre, Cocone.precompose_obj_pt, Functor.mapCocone_pt,
      Cocone.precompose_obj_ι, NatTrans.comp_app, Functor.const_obj_obj, Functor.comp_obj,
      Functor.mapCocone_ι_app, Functor.whiskerLeft_app, conjugateEquiv_apply_app,
      curriedTensor_obj_obj, ihom.ihom_adjunction_unit, curriedTensor_map_app,
      ihom.ihom_adjunction_counit, ← Functor.map_comp, ihom.coev_naturality_assoc, Category.assoc,
      ← ihom.ev_naturality, Functor.id_obj, c, α]
    rw [← whisker_exchange_assoc]
  rw [isSolid, ← hdesc, ← IsColimit.nonempty_isColimit_iff_isIso_desc hc']
  exact ⟨(IsColimit.precomposeHomEquiv (asIso α) _).symm hc'⟩

/-- The free light condensed abelian group `ℤ[ℕ∪{∞}]` is internally projective. -/
instance : InternallyProjective ((free ℤ).obj (ℕ∪{∞}).toCondensed) :=
  internallyProjective_free_natUnionInfty ℤ

/-- `P` is internally projective, being a retract of `ℤ[ℕ∪{∞}]`. -/
instance : InternallyProjective P := .ofRetract P_retract

/-- Internal homs out of `P` form an additive functor. -/
instance : (ihom P).Additive := by
  have h : PreservesColimitsOfSize.{0, 0} (tensorLeft P) :=
    (ihom.adjunction P).leftAdjoint_preservesColimits
  have : PreservesColimitsOfShape (Discrete WalkingPair) (tensorLeft P) :=
    h.preservesColimitsOfShape
  have : PreservesBinaryBiproducts (tensorLeft P) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (tensorLeft P).Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact (ihom.adjunction P).right_adjoint_additive

/-- Internal homs out of the internally projective object `P` preserve finite colimits. -/
instance : PreservesFiniteColimits (ihom P) := by
  have : PreservesLimitsOfSize.{0, 0} (ihom P) :=
    (ihom.adjunction P).rightAdjoint_preservesLimits
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  have : Epi S.g := hS.epi_g
  exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (ihom P)).1
    inferInstance S hS).1, inferInstance⟩

/-- Solid objects are closed under kernels. -/
instance : isSolid.IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨_, k, hk, hf⟩
    exact isSolid.prop_of_isLimit hk (by rintro (_ | _) <;> first | exact hf.1 | exact hf.2)

/-- Solid objects are closed under cokernels. -/
instance : isSolid.IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨_, k, hk, hf⟩
    exact isSolid.prop_of_isColimit hk (by rintro (_ | _) <;> first | exact hf.1 | exact hf.2)

/-- Solid objects are closed under finite products. -/
instance : isSolid.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := inferInstance

/-- The zero object is solid. -/
instance : isSolid.ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := LightCondAb)
    refine ⟨Z, hZ, ?_⟩
    have hz : IsZero ((ihom P).obj Z) := (ihom P).map_isZero hZ
    have h : (MonoidalClosed.pre oneMinusShift).app Z = (hz.iso hz).hom := hz.eq_of_src _ _
    show IsIso ((MonoidalClosed.pre oneMinusShift).app Z)
    rw [h]
    infer_instance

/-- The category of light solid abelian groups is abelian. -/
instance : Abelian Solid := inferInstanceAs (Abelian isSolid.FullSubcategory)

/-- The inclusion of solid objects preserves finite limits. -/
instance : PreservesFiniteLimits isSolid.ι where
  preservesFiniteLimits _ := inferInstance

/-- The inclusion of solid objects preserves finite colimits. -/
instance : PreservesFiniteColimits isSolid.ι where
  preservesFiniteColimits _ := inferInstance

/-- A choice of derived category of light condensed abelian groups. -/
instance instHasDerivedCategoryLightCondAb : HasDerivedCategory LightCondAb :=
  HasDerivedCategory.standard _

/-- A choice of derived category of light solid abelian groups. -/
instance instHasDerivedCategorySolid : HasDerivedCategory Solid :=
  HasDerivedCategory.standard _

/-- **Derived category of light condensed abelian groups.** The derived category of the abelian
category of light condensed abelian groups. -/
abbrev DLightCondAb := DerivedCategory LightCondAb

/-- **Derived category of light solid abelian groups.** The derived category of the abelian
category of light solid abelian groups. -/
abbrev DSolid := DerivedCategory Solid

/- **Hole 4.** The derived solidification functor. -/
/-- **Derived solidification.** A functor from the derived category of light condensed abelian
groups to the derived category of light solid abelian groups.

Separate statements require it to be the left derived functor of degreewise solidification and
left adjoint to the derived inclusion; these determine it up to natural isomorphism.

Source: https://github.com/dagurtomas/LeanCondensed
(LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on
analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics,
https://arxiv.org/pdf/2605.03658 Via leanprover/lean-eval@38361be, problem
`derived_solidification_free_CW_homology`. -/
public def_wanted derivedSolidification : DLightCondAb ⥤ DSolid

/- **Hole 5.** The comparison map from derived solidification to degreewise solidification. -/
/-- **Comparison map from derived to degreewise solidification.** Let $Q$ denote the localization
functors from cochain complexes to derived categories. This is a natural transformation from the
functor sending a cochain complex $K$ of light condensed abelian groups to the derived
solidification of $Q(K)$ to the functor sending $K$ to $Q(\mathrm{Sol}(K))$, where
$\mathrm{Sol}(K)$ is the complex of light solid abelian groups obtained by applying solidification
to $K$ degreewise.

Source: https://github.com/dagurtomas/LeanCondensed
(LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on
analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics,
https://arxiv.org/pdf/2605.03658 Via leanprover/lean-eval@38361be, problem
`derived_solidification_free_CW_homology`. -/
public def_wanted derivedSolidificationCounit :
    DerivedCategory.Q ⋙ ❰derivedSolidification❱ ⟶
      (solidification).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/- **Hole 6.** Derived solidification, together with the comparison map of the previous hole, is
the total left derived functor of degreewise solidification followed by localization. -/
/-- **Derived solidification is the left derived functor of solidification.** Let $Q$ denote the
localization functors from cochain complexes indexed by $\mathbb{Z}$ to derived categories.
Derived solidification, together with the comparison natural transformation from $Q$ followed by
derived solidification to degreewise solidification followed by $Q$, is a left derived functor of
the functor that applies solidification degreewise to a cochain complex of light condensed abelian
groups and then passes to the derived category of light solid abelian groups, with respect to the
quasi-isomorphisms of cochain complexes of light condensed abelian groups.

Source: https://github.com/dagurtomas/LeanCondensed
(LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on
analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics,
https://arxiv.org/pdf/2605.03658 Via leanprover/lean-eval@38361be, problem
`derived_solidification_free_CW_homology`. -/
public def_wanted derivedSolidification_isLeftDerivedFunctor :
    (❰derivedSolidification❱).IsLeftDerivedFunctor ❰derivedSolidificationCounit❱
      (HomologicalComplex.quasiIso LightCondAb (ComplexShape.up ℤ))

/-- **Degreewise inclusion of complexes of light solid abelian groups.** The functor from cochain
complexes indexed by $\mathbb{Z}$ of light solid abelian groups to cochain complexes indexed by
$\mathbb{Z}$ of light condensed abelian groups that applies the inclusion of light solid abelian
groups into light condensed abelian groups in each degree. -/
abbrev inclusionComplexes :
    CochainComplex Solid ℤ ⥤ CochainComplex LightCondAb ℤ :=
  isSolid.ι.mapHomologicalComplex (ComplexShape.up ℤ)

/-- **Derived inclusion of solid abelian groups.** The inclusion $\iota$ of light solid abelian
groups into light condensed abelian groups is exact, so it induces a functor $D(\iota)$ from the
derived category of light solid abelian groups to the derived category of light condensed abelian
groups. -/
abbrev derivedInclusion : DSolid ⥤ DLightCondAb :=
  isSolid.ι.mapDerivedCategory

/-- **The derived inclusion is computed degreewise.** Let $\iota$ be the inclusion of light solid
abelian groups into light condensed abelian groups, $D(\iota)$ the induced derived inclusion, and
$Q$ the localization functors from cochain complexes to derived categories. This is the natural
isomorphism $D(\iota)(Q K) \cong Q(\iota K)$ for cochain complexes $K$ of light solid abelian
groups, where $\iota K$ is $K$ with $\iota$ applied degreewise. -/
abbrev derivedInclusionFactors :
    DerivedCategory.Q ⋙ derivedInclusion ≅ inclusionComplexes ⋙ DerivedCategory.Q :=
  isSolid.ι.mapDerivedCategoryFactors

/-- **Comparison map for the derived inclusion.** Let $\iota$ be the inclusion of light solid
abelian groups into light condensed abelian groups, $D(\iota)$ the induced derived inclusion, and
$Q$ the localization functors from cochain complexes to derived categories. The comparison map is
the natural transformation from $K \mapsto Q(\iota K)$ to $K \mapsto D(\iota)(Q K)$, for cochain
complexes $K$ of light solid abelian groups, where $\iota K$ is $K$ with $\iota$ applied
degreewise; it is the inverse of the natural isomorphism $D(\iota)(Q K) \cong Q(\iota K)$.

With this comparison map, $D(\iota)$ is a right derived functor of the degreewise inclusion with
respect to quasi-isomorphisms. -/
abbrev derivedInclusionComparison :
    inclusionComplexes ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ derivedInclusion :=
  derivedInclusionFactors.inv

/-- The exact derived inclusion is the right derived functor of the degreewise inclusion. -/
instance derivedInclusion_isRightDerivedFunctor :
    derivedInclusion.IsRightDerivedFunctor derivedInclusionComparison
      (HomologicalComplex.quasiIso Solid (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso Solid (ComplexShape.up ℤ)) derivedInclusion
    derivedInclusionFactors

/- **Hole 7.** The derived solidification adjunction: derived solidification is left adjoint to
the derived inclusion. -/
/-- **Derived solidification is left adjoint to the derived inclusion.** An adjunction in which
derived solidification, from the derived category of light condensed abelian groups to the derived
category of light solid abelian groups, is left adjoint to the derived inclusion $D(\iota)$ induced
by the inclusion $\iota$ of light solid abelian groups into light condensed abelian groups.

Source: https://github.com/dagurtomas/LeanCondensed
(LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on
analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics,
https://arxiv.org/pdf/2605.03658 Via leanprover/lean-eval@38361be, problem
`derived_solidification_free_CW_homology`. -/
public def_wanted derivedSolidificationAdjunction : ❰derivedSolidification❱ ⊣ derivedInclusion

/-- **Free light condensed abelian group on a topological space.** For a topological space $X$,
$\mathbb{Z}[X]$ is the free light condensed abelian group on the light condensed set associated
with $X$. -/
abbrev freeLightCondAbOfTop (X : TopCat) : LightCondAb :=
  (free ℤ).obj X.toLightCondSet

/-- **Free light condensed abelian group functor on topological spaces.** The functor from
topological spaces to light condensed abelian groups sending a space $X$ to the free light
condensed abelian group $\mathbb{Z}[X]$ on the light condensed set associated with $X$. -/
abbrev freeLightCondAbOfTopFunctor : TopCat ⥤ LightCondAb :=
  topCatToLightCondSet ⋙ free ℤ

/-- **Singular homology as a light condensed abelian group.** For a topological space $X$ and
$n \in \mathbb{N}$, this is the discrete light condensed abelian group on the $n$-th integral
singular homology group $H_n(X; \mathbb{Z})$. -/
abbrev singularHomologyLightCondAb (X : TopCat) (n : ℕ) : LightCondAb :=
  (LightCondensed.discrete (ModuleCat ℤ)).obj
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X)

/-- **The singular chain complex as a complex of light condensed abelian groups.** This is the
functor from topological spaces to cochain complexes of light condensed abelian groups sending a
space $X$ to the complex whose term in degree $-n$, for $n \ge 0$, is the discrete light condensed
abelian group on the integral singular $n$-chains $C_n(X; \mathbb{Z})$, with the singular boundary
maps as differentials and zero in positive degrees. -/
abbrev singularChainsLightCondAbComplexFunctor :
    TopCat ⥤ CochainComplex LightCondAb ℤ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)) ⋙
    (LightCondensed.discrete (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    ComplexShape.embeddingDownNat.extendFunctor LightCondAb

/-- **The singular chain functor into the derived category.** This is the functor from topological
spaces to the derived category of light condensed abelian groups sending a space $X$ to its
integral singular chain complex, regarded as a cochain complex of discrete light condensed abelian
groups with the $n$-chains in degree $-n$. -/
abbrev singularChainsLightCondAbDerivedFunctor : TopCat ⥤ DLightCondAb :=
  singularChainsLightCondAbComplexFunctor ⋙ DerivedCategory.Q

/-- **The singular chains of a space in the derived category.** For a topological space $X$, this
is the integral singular chain complex of $X$, regarded as a cochain complex of discrete light
condensed abelian groups with the $n$-chains in degree $-n$, as an object of the derived category
of light condensed abelian groups. -/
abbrev singularChainsLightCondAbDerived (X : TopCat) : DLightCondAb :=
  singularChainsLightCondAbDerivedFunctor.obj X

/-- **Spaces admitting a CW complex structure.** A topological space $X$ has this property when
it admits a classical CW complex structure whose underlying set is all of $X$. -/
abbrev isCWTopCat : ObjectProperty TopCat :=
  fun X ↦ Nonempty (Topology.CWComplex (Set.univ : Set X))

/-- **The category of spaces admitting a CW structure.** The full subcategory of the category of
topological spaces whose objects are the spaces $X$ admitting a classical CW complex structure
with underlying set all of $X$; its morphisms are all continuous maps between such spaces. -/
abbrev CWTopCat : Type _ := isCWTopCat.FullSubcategory

namespace CWTopCat

instance (X : CWTopCat) : Topology.CWComplex (Set.univ : Set X.obj) :=
  Classical.choice X.property

/-- **Inclusion of CW spaces into topological spaces.** The inclusion functor from the full
subcategory of topological spaces admitting a classical CW complex structure into the category of
topological spaces. -/
abbrev toTopCat : CWTopCat ⥤ TopCat := isCWTopCat.ι

end CWTopCat

/- **Hole 8.** The functor sending a CW complex to the derived inclusion of the derived
solidification of the free light condensed abelian group on it. -/
/-- **Derived solidification on CW complexes.** A functor from the category of topological spaces
admitting a CW complex structure, with all continuous maps as morphisms, to the derived category
of light condensed abelian groups.

A separate specification identifies it, up to natural isomorphism, with the functor sending $X$
to the derived inclusion of the derived solidification of the free light condensed abelian group
$\mathbb{Z}[X]$, viewed as a complex concentrated in degree $0$.

Source: https://github.com/dagurtomas/LeanCondensed
(LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on
analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics,
https://arxiv.org/pdf/2605.03658 Via leanprover/lean-eval@38361be, problem
`derived_solidification_free_CW_homology`. -/
public def_wanted derivedSolidificationFreeCWFunctor : CWTopCat ⥤ DLightCondAb

/- **Hole 9.** The specification identifying `derivedSolidificationFreeCWFunctor` with the
expected composite functor. -/
/-- **Natural isomorphism specifying derived solidification on CW complexes.** A natural
isomorphism between the derived solidification functor on CW complexes and the composite functor
that sends a topological space $X$ admitting a CW complex structure to the free light condensed
abelian group $\mathbb{Z}[X]$, views it as a complex concentrated in degree $0$ in the derived
category of light condensed abelian groups, applies derived solidification, and then applies the
derived inclusion of light solid abelian groups into light condensed abelian groups. Both are
functors from the category of topological spaces admitting a CW complex structure, with all
continuous maps as morphisms, to the derived category of light condensed abelian groups.

Source: https://github.com/dagurtomas/LeanCondensed
(LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on
analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics,
https://arxiv.org/pdf/2605.03658 Via leanprover/lean-eval@38361be, problem
`derived_solidification_free_CW_homology`. -/
public def_wanted derivedSolidificationFreeCWFunctorSpec :
    ❰derivedSolidificationFreeCWFunctor❱ ≅
      CWTopCat.toTopCat ⋙ freeLightCondAbOfTopFunctor ⋙ DerivedCategory.singleFunctor LightCondAb 0 ⋙
        ❰derivedSolidification❱ ⋙ derivedInclusion

/-- **The singular chain functor on CW spaces.** This is the functor from the category of
topological spaces admitting a CW complex structure, with all continuous maps as morphisms, to the
derived category of light condensed abelian groups sending $X$ to its integral singular chain
complex, regarded as a cochain complex of discrete light condensed abelian groups with the
$n$-chains in degree $-n$. -/
abbrev singularChainsLightCondAbCWDerivedFunctor : CWTopCat ⥤ DLightCondAb :=
  CWTopCat.toTopCat ⋙ singularChainsLightCondAbDerivedFunctor

/- **Hole 10.** The derived comparison theorem, naturally in a CW complex `X`: after applying the
exact derived inclusion from solid light condensed abelian groups to light condensed abelian groups,
the derived solidification of the free light condensed abelian group on `X` is the integral singular
chain complex of `X` as a derived object of light condensed abelian groups. -/
/-- **Derived solidification of free CW complexes computes singular chains.** A natural
isomorphism of functors from the category of spaces admitting a CW structure to the derived
category of light condensed abelian groups, from the derived solidification functor $F$ to the
integral singular chain complex functor. Here $F(X)$ is the derived inclusion of the derived
solidification of the free light condensed abelian group $\mathbb{Z}[X]$ placed in degree $0$ (up
to a specified natural isomorphism), and the singular chain complex of $X$ is viewed as a complex
of discrete light condensed abelian groups with chains of degree $n$ in cohomological degree $-n$.

Source: https://github.com/dagurtomas/LeanCondensed
(LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on
analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics,
https://arxiv.org/pdf/2605.03658 Via leanprover/lean-eval@38361be, problem
`derived_solidification_free_CW_homology`. -/
public def_wanted derivedSolidification_free_CW_derivedNatIso :
    ❰derivedSolidificationFreeCWFunctor❱ ≅ singularChainsLightCondAbCWDerivedFunctor

/-- **Pointwise derived comparison for CW complexes.** For a topological space $X$ with a CW
complex structure on all of $X$, an isomorphism in the derived category of light condensed abelian
groups from the derived inclusion of the derived solidification of the free light condensed
abelian group $\mathbb{Z}[X]$, placed in degree $0$, to the integral singular chain complex of $X$,
viewed as a complex of discrete light condensed abelian groups with chains of degree $n$ placed in
cohomological degree $-n$. -/
public def_wanted derivedSolidification_free_CW_derivedIso
    (X : TopCat) [Topology.CWComplex (Set.univ : Set X)] :
    derivedInclusion.obj
      ((❰derivedSolidification❱).obj
        ((DerivedCategory.singleFunctor LightCondAb 0).obj (freeLightCondAbOfTop X))) ≅
      singularChainsLightCondAbDerived X

/-- **The pointwise derived comparison is the component of the natural one.** Let $X$ be a
topological space with a CW complex structure on all of $X$, regarded as an object of the category
of spaces admitting a CW structure, and let $\mathbb{Z}[X]$ be the free light condensed abelian
group on $X$. Let $F$ be the derived solidification functor on spaces admitting a CW structure,
let $\sigma$ be the natural isomorphism from $F$ to the functor sending $X$ to the derived
inclusion of the derived solidification of $\mathbb{Z}[X]$ placed in degree $0$, and let $\nu$ be
the natural isomorphism from $F$ to the integral singular chain complex functor with values in the
derived category of light condensed abelian groups. Then the pointwise isomorphism $\phi_X$ from
the derived inclusion of the derived solidification of $\mathbb{Z}[X]$ (placed in degree $0$) to
the singular chain complex of $X$ equals $\nu_X \circ \sigma_X^{-1}$. -/
public theorem_wanted derivedSolidification_free_CW_derivedIso_eq
    (X : TopCat) [Topology.CWComplex (Set.univ : Set X)] :
    ❰derivedSolidification_free_CW_derivedIso❱ X =
      (❰derivedSolidificationFreeCWFunctorSpec❱.app ⟨X, ⟨inferInstance⟩⟩).symm.trans
        (❰derivedSolidification_free_CW_derivedNatIso❱.app ⟨X, ⟨inferInstance⟩⟩)

/- **Hole 11.** For a CW complex `X`, the homology of the derived solidification of the free
light condensed abelian group on `X` is integral singular homology.  Since the derived category
is cohomologically indexed, the `n`-th singular homology group occurs in degree `-n`. -/
/-- **Derived solidification computes singular homology.** Let $X$ be a topological space
equipped with a CW complex structure, let $n$ be a natural number, and let $\mathbb{Z}[X]$ be the
free light condensed abelian group on $X$, viewed as a complex concentrated in degree $0$ in the
derived category of light condensed abelian groups. Apply derived solidification to
$\mathbb{Z}[X]$, take the homology in cohomological degree $-n$, which is a light solid abelian
group, and regard it as a light condensed abelian group. This is an isomorphism between the
resulting light condensed abelian group and the $n$-th singular homology group $H_n(X; \mathbb{Z})$
of $X$ with integer coefficients, regarded as a discrete light condensed abelian group.

The derived category is cohomologically indexed, so the $n$-th homology group sits in degree $-n$.

Source: https://github.com/dagurtomas/LeanCondensed
(LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on
analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics,
https://arxiv.org/pdf/2605.03658 Via leanprover/lean-eval@38361be, problem
`derived_solidification_free_CW_homology`. -/
public def_wanted derivedSolidification_free_CW_homologyIso
    (X : TopCat) [Topology.CWComplex (Set.univ : Set X)] (n : ℕ) :
    isSolid.ι.obj
      ((DerivedCategory.homologyFunctor Solid (-(n : ℤ))).obj
        ((❰derivedSolidification❱).obj
          ((DerivedCategory.singleFunctor LightCondAb 0).obj (freeLightCondAbOfTop X)))) ≅
      singularHomologyLightCondAb X n

/- **Hole 12.** The theorem form of `derivedSolidification_free_CW_homologyIso`: the derived
solidification of the free light condensed abelian group on a CW complex computes integral
singular homology. -/
/-- **Homology of the derived solidification of a free CW complex.** Let $X$ be a topological space
with a CW complex structure on all of $X$, let $\mathbb{Z}[X]$ be the free light condensed abelian
group on $X$, and let $n$ be a natural number. Then the cohomology in degree $-n$ of the derived
solidification of $\mathbb{Z}[X]$ placed in degree $0$, a light solid abelian group regarded as a
light condensed abelian group, is isomorphic to the integral singular homology group
$H_n(X; \mathbb{Z})$ viewed as a discrete light condensed abelian group.

Source: https://github.com/dagurtomas/LeanCondensed
(LeanCondensed/Projects/DerivedSolidCWHomology.lean); D. Clausen and P. Scholze, lectures on
analytic stacks and light condensed mathematics.; P. Scholze, Lectures on Condensed Mathematics,
https://arxiv.org/pdf/2605.03658 Via leanprover/lean-eval@38361be, problem
`derived_solidification_free_CW_homology`. -/
public theorem_wanted derivedSolidification_free_CW_homology
    (X : TopCat) [Topology.CWComplex (Set.univ : Set X)] (n : ℕ) :
    Nonempty
      (isSolid.ι.obj
        ((DerivedCategory.homologyFunctor Solid (-(n : ℤ))).obj
          ((❰derivedSolidification❱).obj
            ((DerivedCategory.singleFunctor LightCondAb 0).obj (freeLightCondAbOfTop X)))) ≅
        singularHomologyLightCondAb X n)

end Solid

end LightCondensed

end

end MathlibExt.Topology.DerivedSolidCWHomologyWanted

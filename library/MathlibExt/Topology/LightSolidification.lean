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
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.CondensedMathematics.DerivedSolidCWHomology`, problem
`derived_solidification_free_CW_homology` (manifest
`manifests/problems/derived_solidification_free_CW_homology.toml`, rev 1,
submitter Dagur Asgeirsson, status active),
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. The definitions and lemmas through `Solid` were moved from
`WantedExt.Topology.DerivedSolidCWHomologyWanted`, retaining its namespace.
The construction of the reflector, its adjunction and additivity are new here.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Generator.Type
public import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.Condensed.Light.AB
public import Mathlib.Condensed.Light.Monoidal
public import Mathlib.Condensed.Light.Sequence

/-!
# Solidification of light condensed abelian groups

Test invertibility of the endomorphism of the internal Hom on maps from a separator `G`.
By tensor-Hom adjunction this says precisely that the object is local for the single map
`oneMinusShift ▷ G`. Local presentability gives a cardinal for which its source and target
are presentable, so the orthogonal reflection construction gives the required left adjoint.
-/

@[expose] public section

namespace MathlibExt.Topology.DerivedSolidCWHomologyWanted

open CategoryTheory Limits LightProfinite OnePoint LightCondensed MonoidalCategory MonoidalClosed

noncomputable section

namespace LightProfinite

/-- **The shift map on $\mathbb{N} \cup \{\infty\}$.** Write $\mathbb{N} \cup \{\infty\}$ for the
one-point compactification of $\mathbb{N}$, viewed as a light profinite set. The shift map is the
continuous map $\mathbb{N} \cup \{\infty\} \to \mathbb{N} \cup \{\infty\}$ sending $n$ to $n + 1$
and $\infty$ to $\infty$. -/
def shift : ℕ∪{∞} ⟶ ℕ∪{∞} := ConcreteCategory.ofHom {
  toFun
    | ∞ => ∞
    | OnePoint.some n => (n + 1 : ℕ)
  continuous_toFun := by
    rw [OnePoint.continuous_iff_from_nat, Filter.tendsto_add_atTop_iff_nat, tendsto_atTop_nhds]
    intro U h hU
    simp only [isOpen_iff_of_mem h, isClosed_discrete, isCompact_iff_finite, true_and] at hU
    refine ⟨sSup (Option.some ⁻¹' U)ᶜ + 1, fun n hn ↦ by
      simpa using! notMem_of_csSup_lt (Nat.succ_le_iff.mp hn) (Set.Finite.bddAbove hU)⟩ }

end LightProfinite

namespace LightCondensed

/-- **Inclusion of the point at infinity.** The morphism of light profinite spaces from the
one-point space to the one-point compactification $\mathbb{N} \cup \{\infty\}$ of $\mathbb{N}$
that sends the point to $\infty$. -/
def ι : LightProfinite.of PUnit.{1} ⟶ ℕ∪{∞} :=
  ConcreteCategory.ofHom ⟨fun _ ↦ ∞, continuous_const⟩

/-- **Splitting of the inclusion of the point at infinity.** The inclusion of the point at infinity
into the one-point compactification $\mathbb{N} \cup \{\infty\}$ of $\mathbb{N}$ is a split
monomorphism of light profinite spaces, with retraction the unique map from
$\mathbb{N} \cup \{\infty\}$ to the one-point space. -/
def ι_split : SplitMono ι where
  retraction := ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  id := rfl

/-- **The map ℤ[∞] → ℤ[ℕ ∪ {∞}].** For a light profinite set $S$, let $\mathbb{Z}[S]$ be the free
light condensed abelian group on $S$, and let $\iota$ be the inclusion of the point $\infty$ into
$\mathbb{N} \cup \{\infty\}$. This is the morphism
$\mathbb{Z}[\infty] \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}]$ induced by $\iota$, where
$\mathbb{Z}[\infty]$ is the free light condensed abelian group on a point. -/
def P_map :
    (free ℤ).obj (LightProfinite.of PUnit.{1}).toCondensed ⟶ (free ℤ).obj (ℕ∪{∞}).toCondensed :=
  (lightProfiniteToLightCondSet ⋙ free ℤ).map ι

/-- **The light condensed abelian group P.** For a light profinite set $S$, let $\mathbb{Z}[S]$ be
the free light condensed abelian group on $S$, and let $\mathbb{N} \cup \{\infty\}$ be the
one-point compactification of $\mathbb{N}$. Then
$P = \mathbb{Z}[\mathbb{N} \cup \{\infty\}]/\mathbb{Z}[\infty]$ is the cokernel of the morphism
$\mathbb{Z}[\infty] \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}]$ induced by the inclusion of the
point $\infty$. -/
def P : LightCondAb := cokernel P_map

/-- **The projection onto P.** Write $\mathbb{Z}[S]$ for the free light condensed abelian group on
a light profinite set $S$, and let $P = \mathbb{Z}[\mathbb{N} \cup \{\infty\}]/\mathbb{Z}[\infty]$.
This is the quotient map $\mathbb{Z}[\mathbb{N} \cup \{\infty\}] \to P$, the cokernel projection
of the map $\mathbb{Z}[\infty] \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}]$ induced by the
inclusion of the point $\infty$. -/
def P_proj : (free ℤ).obj (ℕ∪{∞}).toCondensed ⟶ P := cokernel.π _

/-- **The short complex defining $P$.** Write $\mathbb{N} \cup \{\infty\}$ for the one-point
compactification of $\mathbb{N}$, viewed as a light profinite set, and $\mathbb{Z}[S]$ for the free
light condensed abelian group on a light profinite set $S$, with $\mathbb{Z}[\infty]$ the one on a
point. This is the short complex of light condensed abelian groups
$\mathbb{Z}[\infty] \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}] \to P$ whose first map is induced by
the inclusion of the point $\infty$ and whose second map is the cokernel projection onto
$P = \mathbb{Z}[\mathbb{N} \cup \{\infty\}]/\mathbb{Z}[\infty]$. -/
def PSequence : ShortComplex LightCondAb :=
  ShortComplex.mk P_map P_proj (cokernel.condition _)

/-- **Short exactness of the sequence defining $P$.** Write $\mathbb{N} \cup \{\infty\}$ for the
one-point compactification of $\mathbb{N}$, viewed as a light profinite set, and $\mathbb{Z}[S]$ for
the free light condensed abelian group on a light profinite set $S$, with $\mathbb{Z}[\infty]$ the
one on a point. The short complex of light condensed abelian groups
$\mathbb{Z}[\infty] \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}] \to P$, whose first map is induced
by the inclusion of the point $\infty$ and whose second map is the cokernel projection onto
$P = \mathbb{Z}[\mathbb{N} \cup \{\infty\}]/\mathbb{Z}[\infty]$, is short exact: the first map is
a monomorphism, the second map is an epimorphism, and the sequence is exact in the middle. -/
lemma PSequence_exact : PSequence.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_
    (SplitMono.mono (ι_split.map (lightProfiniteToLightCondSet ⋙ free ℤ)))
    coequalizer.π_epi
  erw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero,
    ← kernel.condition P_proj]
  rfl

/-- **A splitting of the sequence defining $P$.** Write $\mathbb{N} \cup \{\infty\}$ for the
one-point compactification of $\mathbb{N}$, viewed as a light profinite set, and $\mathbb{Z}[S]$ for
the free light condensed abelian group on a light profinite set $S$, with $\mathbb{Z}[\infty]$ the
one on a point. Let $f \colon \mathbb{Z}[\infty] \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}]$ be
induced by the inclusion of the point $\infty$, and let
$g \colon \mathbb{Z}[\mathbb{N} \cup \{\infty\}] \to P$ be the cokernel projection onto
$P = \mathbb{Z}[\mathbb{N} \cup \{\infty\}]/\mathbb{Z}[\infty]$. This is a chosen splitting of the
short exact sequence of light condensed abelian groups
$\mathbb{Z}[\infty] \xrightarrow{f} \mathbb{Z}[\mathbb{N} \cup \{\infty\}] \xrightarrow{g} P$,
that is, maps $r \colon \mathbb{Z}[\mathbb{N} \cup \{\infty\}] \to \mathbb{Z}[\infty]$ and
$s \colon P \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}]$ such that $r \circ f = \mathrm{id}$,
$g \circ s = \mathrm{id}$ and $f \circ r + s \circ g = \mathrm{id}$, where $r$ is induced by the
map from $\mathbb{N} \cup \{\infty\}$ to the point. -/
def PSequence_split : PSequence.Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _
    PSequence_exact.exact _
    (ι_split.map (lightProfiniteToLightCondSet ⋙ free ℤ)).id
    coequalizer.π_epi

/-- **P is a retract of ℤ[ℕ ∪ {∞}].** Write $\mathbb{Z}[S]$ for the free light condensed abelian
group on a light profinite set $S$. The quotient
$P = \mathbb{Z}[\mathbb{N} \cup \{\infty\}]/\mathbb{Z}[\infty]$ by the image of the map induced by
the inclusion of the point $\infty$ is a retract of $\mathbb{Z}[\mathbb{N} \cup \{\infty\}]$: the
short exact sequence
$0 \to \mathbb{Z}[\infty] \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}] \to P \to 0$ splits, and a
section of the projection $\mathbb{Z}[\mathbb{N} \cup \{\infty\}] \to P$ from this splitting,
together with the projection, exhibits the retraction. -/
def P_retract : Retract P ((free ℤ).obj (ℕ∪{∞}).toCondensed) where
  i := _
  r := _
  retract := PSequence_split.s_g

/-- **Maps out of P.** Write $\mathbb{Z}[S]$ for the free light condensed abelian group on a light
profinite set $S$, and let $P = \mathbb{Z}[\mathbb{N} \cup \{\infty\}]/\mathbb{Z}[\infty]$ be the
cokernel of the map $\mathbb{Z}[\infty] \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}]$ induced by the
inclusion of the point $\infty$. Let $A$ be a light condensed abelian group and let
$f \colon \mathbb{Z}[\mathbb{N} \cup \{\infty\}] \to A$ be a morphism whose composite with this
map is zero. Then $f$ factors through the projection
$\mathbb{Z}[\mathbb{N} \cup \{\infty\}] \to P$, and this is the induced morphism $P \to A$. -/
def P_homMk (A : LightCondAb) (f : (free ℤ).obj (ℕ∪{∞}).toCondensed ⟶ A)
    (hf : P_map ≫ f = 0) : P ⟶ A := cokernel.desc _ f hf

/-- **One minus shift on ℤ[ℕ ∪ {∞}].** Let $\mathbb{Z}[\mathbb{N} \cup \{\infty\}]$ be the free
light condensed abelian group on the light profinite set $\mathbb{N} \cup \{\infty\}$, and let
$\mathrm{shift}$ be its endomorphism induced by the map $n \mapsto n + 1$, $\infty \mapsto \infty$.
This is the endomorphism $1 - \mathrm{shift}$ of $\mathbb{Z}[\mathbb{N} \cup \{\infty\}]$. -/
def oneMinusShift' : (free ℤ).obj (ℕ∪{∞}).toCondensed ⟶ (free ℤ).obj (ℕ∪{∞}).toCondensed :=
  𝟙 _ - (lightProfiniteToLightCondSet ⋙ free ℤ).map LightProfinite.shift

set_option backward.isDefEq.respectTransparency false in
/-- **One minus shift on P.** Write $\mathbb{Z}[S]$ for the free light condensed abelian group on
a light profinite set $S$, let $\mathbb{N} \cup \{\infty\}$ be the one-point compactification of
$\mathbb{N}$, and let $P = \mathbb{Z}[\mathbb{N} \cup \{\infty\}]/\mathbb{Z}[\infty]$ be the
cokernel of the map induced by the inclusion of the point $\infty$. Let $\mathrm{shift}$ be the
endomorphism of $\mathbb{Z}[\mathbb{N} \cup \{\infty\}]$ induced by $n \mapsto n + 1$,
$\infty \mapsto \infty$. The endomorphism $1 - \mathrm{shift}$ vanishes on $\mathbb{Z}[\infty]$,
so it factors through a morphism $P \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}]$. Composing this
morphism with the projection onto $P$ gives the induced endomorphism $1 - \mathrm{shift}$ of
$P$. -/
def oneMinusShift : P ⟶ P := by
  refine P_homMk _ oneMinusShift' ?_ ≫ P_proj
  rw [oneMinusShift', Preadditive.comp_sub]
  simp only [sub_eq_zero, P_map, ← Functor.map_comp]
  rfl

/-- **Solid light condensed abelian groups.** Write $\mathbb{Z}[S]$ for the free light condensed
abelian group on a light profinite set $S$, let $\mathbb{N} \cup \{\infty\}$ be the one-point
compactification of $\mathbb{N}$, and let
$P = \mathbb{Z}[\mathbb{N} \cup \{\infty\}]/\mathbb{Z}[\infty]$ be the cokernel of the map induced
by the inclusion of the point $\infty$. The shift $n \mapsto n + 1$, $\infty \mapsto \infty$
induces an endomorphism $1 - \mathrm{shift}$ of $\mathbb{Z}[\mathbb{N} \cup \{\infty\}]$, and
hence of $P$. A light condensed abelian group $A$ is *solid* if precomposition with this
endomorphism of $P$ is an isomorphism from the internal hom $\underline{\mathrm{Hom}}(P, A)$ to
itself. -/
def isSolid : ObjectProperty LightCondAb :=
  fun A ↦ IsIso ((MonoidalClosed.pre oneMinusShift).app A)

/-- **The solidity class.** For a light condensed abelian group $A$, the class asserting that $A$
is solid. -/
abbrev IsSolid (A : LightCondAb) := isSolid.Is A

/-- **The category of light solid abelian groups.** Write $\mathbb{Z}[S]$ for the free light
condensed abelian group on a light profinite set $S$, let $\mathbb{N} \cup \{\infty\}$ be the
one-point compactification of $\mathbb{N}$, viewed as a light profinite set, write $\mathrm{pt}$ for
the one-point light profinite set, and let $P$ be the cokernel of the map
$\mathbb{Z}[\mathrm{pt}] \to \mathbb{Z}[\mathbb{N} \cup \{\infty\}]$ induced by the inclusion of
the point $\infty$. The endomorphism $1 - \mathrm{shift}$ of
$\mathbb{Z}[\mathbb{N} \cup \{\infty\}]$, where $\mathrm{shift}$ is induced by $n \mapsto n + 1$
and $\infty \mapsto \infty$, descends to an endomorphism of $P$. A light condensed abelian group
$A$ is solid when this endomorphism of $P$ induces an isomorphism of internal homs
$\underline{\mathrm{Hom}}(P, A) \to \underline{\mathrm{Hom}}(P, A)$. The category of light solid
abelian groups is the full subcategory of light condensed abelian groups on the solid objects. -/
abbrev Solid : Type _ := isSolid.FullSubcategory

namespace Solid

open Opposite

-- Free on one generator gives a small strong generator of finitely presentable modules.
private lemma modulesLocallyPresentable (κ : Cardinal.{0}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable (ModuleCat.{0} ℤ) κ := by
  have h := Types.isSeparator_punit.leftAdjoint_obj (ModuleCat.adj ℤ)
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨.singleton ((ModuleCat.free ℤ).obj PUnit), inferInstance, ?_, ?_⟩
  · rw [ObjectProperty.isStrongGenerator_iff]
    exact ⟨h, fun _ _ i _ hi ↦ (ObjectProperty.IsDetecting.isIso_iff_of_mono
      h.isDetector i).2 hi⟩
  · rw [ObjectProperty.singleton_le_iff, isCardinalPresentable_iff]
    have : (forget (ModuleCat ℤ)).IsCardinalAccessible κ := by
      constructor
      intro J _ _
      have := isFiltered_of_isCardinalFiltered J κ
      infer_instance
    have : IsCardinalPresentable PUnit.{1} κ := by
      rw [Types.isCardinalPresentable_iff]
      exact hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
    exact (ModuleCat.adj ℤ).isCardinalPresentable_leftAdjoint_obj κ PUnit

-- Filtered colimits preserve finite limits in modules, hence the coherent sheaf condition.
private lemma lightCondAbLocallyPresentable : IsLocallyPresentable.{0} LightCondAb := by
  let κ := Cardinal.aleph0.{0}
  have : Fact κ.IsRegular := Cardinal.fact_isRegular_aleph0
  have := modulesLocallyPresentable κ
  have : (sheafToPresheaf (coherentTopology LightProfinite.{0})
      (ModuleCat.{0} ℤ)).IsCardinalAccessible κ := by
    constructor
    intro J _ _
    have := isFiltered_of_isCardinalFiltered J κ
    constructor
    intro F
    suffices CreatesColimit F (sheafToPresheaf _ _) from inferInstance
    refine Sheaf.createsColimitOfIsSheaf _ fun c hc ↦ ?_
    rw [Presheaf.isSheaf_of_iso_iff (hc.coconePointUniqueUpToIso (pointwiseIsColimit _))]
    apply Presheaf.isSheaf_coherent_of_hasPullbacks_comp _ colim
    rw [Presheaf.isSheaf_iff_isLimit]
    intro X S hS
    refine ⟨evaluationJointlyReflectsLimits _ fun j ↦ ?_⟩
    exact ((Presheaf.isSheaf_iff_isLimit _ _).mp (F.obj j).property S hS).some
  exact ⟨κ, inferInstance, (sheafificationAdjunction _ _).isCardinalLocallyPresentable κ⟩

-- The internal Hom test is equivalent to orthogonality to one morphism.
private lemma localTest {X : LightCondAb} (f : X ⟶ X) :
    (fun A ↦ IsIso ((MonoidalClosed.pre f).app A) : ObjectProperty LightCondAb) =
      (MorphismProperty.single (f ▷ separator LightCondAb)).isLocal := by
  let G := separator LightCondAb
  have : (coyoneda.obj (op G)).ReflectsIsomorphisms :=
    (isDetector_iff_reflectsIsomorphisms_coyoneda_obj _).mp (isDetector_separator _)
  ext A
  rw [MorphismProperty.isLocal_single_iff_bijective, ← isIso_iff_of_reflects_iso _
    (coyoneda.obj (op G)), isIso_iff_bijective]
  let e := (ihom.adjunction X).homEquiv G A
  change Function.Bijective (fun g : G ⟶ (ihom X).obj A ↦ g ≫ (pre f).app A) ↔ _
  rw [← Function.Bijective.of_comp_iff _ e.bijective]
  change Function.Bijective (fun g : X ⊗ G ⟶ A ↦ curry g ≫ (pre f).app A) ↔ _
  simp only [curry_pre_app]
  exact Function.Bijective.of_comp_iff' e.bijective (fun g : X ⊗ G ⟶ A ↦ f ▷ G ≫ g)

/-- The inclusion of light solid abelian groups into light condensed abelian groups
is a right adjoint. -/
instance instIsRightAdjointInclusion : isSolid.ι.IsRightAdjoint := by
  unfold isSolid
  rw [localTest oneMinusShift]
  have := lightCondAbLocallyPresentable
  have : HasColimitsOfSize.{0, 0} LightCondAb := IsGrothendieckAbelian.hasColimits _
  obtain ⟨κ, hκ, h⟩ := Functor.IsAccessible.exists_cardinal.{0}
    (coyoneda.obj (op (P ⊗ separator LightCondAb)))
  apply MorphismProperty.isRightAdjoint_ι_isLocal _ κ
  rintro _ _ _ ⟨_⟩
  exact ⟨h, h⟩

/-- **Solidification.** The left adjoint to the inclusion of the full subcategory of light
solid abelian groups into light condensed abelian groups.
The reflector is constructed here by orthogonal reflection.

Source: Statement via `leanprover/lean-eval@38361be`, problem
`derived_solidification_free_CW_homology` (not read; unverified). The original credits are
https://github.com/dagurtomas/LeanCondensed (`LeanCondensed/Projects/DerivedSolidCWHomology.lean`)
(not read; unverified); D. Clausen and P. Scholze, lectures on analytic stacks and light
condensed mathematics (not read; unverified);
[P. Scholze, *Lectures on Condensed Mathematics*][scholzeCondensed260503658]
(not read; unverified). -/
def solidification : LightCondAb ⥤ Solid :=
  isSolid.ι.leftAdjoint

/-- **Solidification adjunction.** Solidification of light condensed abelian groups is left
adjoint to the inclusion of the full subcategory of light solid abelian groups.
The adjunction is constructed here from the reflection.

Source: Statement via `leanprover/lean-eval@38361be`, problem
`derived_solidification_free_CW_homology` (not read; unverified). The original credits are
https://github.com/dagurtomas/LeanCondensed (`LeanCondensed/Projects/DerivedSolidCWHomology.lean`)
(not read; unverified); D. Clausen and P. Scholze, lectures on analytic stacks and light
condensed mathematics (not read; unverified);
[P. Scholze, *Lectures on Condensed Mathematics*][scholzeCondensed260503658]
(not read; unverified). -/
def solidificationAdjunction : solidification ⊣ isSolid.ι :=
  Adjunction.ofIsRightAdjoint isSolid.ι

/-- Solidification is additive because its right adjoint is additive.
The proof is derived here from the adjunction.

Source: Statement via `leanprover/lean-eval@38361be`, problem
`derived_solidification_free_CW_homology` (not read; unverified). The original credits are
https://github.com/dagurtomas/LeanCondensed (`LeanCondensed/Projects/DerivedSolidCWHomology.lean`)
(not read; unverified); D. Clausen and P. Scholze, lectures on analytic stacks and light
condensed mathematics (not read; unverified);
[P. Scholze, *Lectures on Condensed Mathematics*][scholzeCondensed260503658]
(not read; unverified). -/
instance solidification_additive : (solidification).Additive :=
  solidificationAdjunction.left_adjoint_additive

end Solid

end LightCondensed

end

end MathlibExt.Topology.DerivedSolidCWHomologyWanted

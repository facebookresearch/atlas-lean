/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeExactCoefficientModels
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Faithful exact readers of actual relative coefficient-row models

A faithful additive functor between abelian categories that preserves finite
limits and colimits detects short exactness of an original short complex.
For the actual relative derived coefficient row, the earned original adapted
model isomorphism identifies this test with the original coefficient row at
$\Phi'J$.

The reader assumptions are explicit finite exactness and faithfulness. No raw
nonflat tensor functor or arbitrary reader is asserted to meet them, and the
result makes no claim about reflection of splitting by faithfulness alone.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe uA' vA' uC vC uC' vC' uD vD uD' vD' uE' vE' uZ vZ

namespace CategoryTheory.Functor

private lemma faithful_exact_reader_shortExact_iff
    {E Z : Type*} [Category* E] [Category* Z] [Abelian E] [Abelian Z]
    (P : E ⥤ Z) [P.Additive] [P.Faithful]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P] (S : ShortComplex E) :
    (S.map P).ShortExact ↔ S.ShortExact := by
  constructor
  · intro hs
    have he : S.Exact := (S.exact_map_iff_of_faithful P).1 hs.exact
    letI : Mono (P.map S.f) := hs.mono_f
    letI : Epi (P.map S.g) := hs.epi_g
    exact
      { exact := he
        mono_f := Functor.mono_of_mono_map S.f P
        epi_g := Functor.epi_of_epi_map S.g P }
  · intro hs
    exact hs.map_of_exact P

variable {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E' : Type uE'} [Category.{vE'} E'] [Abelian E']
  {Z : Type uZ} [Category.{vZ} Z] [Abelian Z]
  {W : MorphismProperty C} {W' : MorphismProperty C'} {W_A' : MorphismProperty A'}
  [W'.IsStableUnderComposition]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (S : ShortComplex (C' ⥤ E'))
  [S.X₁.HasRightDerivedFunctor W'] [S.X₂.HasRightDerivedFunctor W']
  [S.X₃.HasRightDerivedFunctor W']

/-- **A faithful exact reader detects short exactness on the actual original adapted row.**
For the specified $u,v$, the derived coefficient row remains short exact after
$P$ exactly when the original row at $\Phi'J$ is short exact. Native exactness
reflection and the earned relative model isomorphism prove the equivalence.
No comparison-isomorphism or reader-exactness outcome is supplied as a premise.

Source: derived here. -/
theorem relativeDerivedCoefficientRow_faithfulExactReader_shortExact_iff
    (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
    (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)
    (J : A') {K I : C} (u : K ⟶ I) (hu : W u)
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (P : E' ⥤ Z) [P.Additive] [P.Faithful]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P] :
    ((rightDerivedCoefficientShortComplex L' W' S (B.obj (L.obj K))).map P).ShortExact ↔
      (S.map ((evaluation C' E').obj (Φ'.functor.obj J))).ShortExact := by
  exact (faithful_exact_reader_shortExact_iff P _).trans
    (relativeDerivedCoefficientRow_shortExact_iff Γ L L' B ω S Φ' h₁ h₂ h₃ J u hu v hv)

end CategoryTheory.Functor

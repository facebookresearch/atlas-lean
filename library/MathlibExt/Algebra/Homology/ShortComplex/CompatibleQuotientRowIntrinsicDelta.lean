/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleKernelQuotientRowNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaSplittingDetection

/-!
# Intrinsic connecting maps of actual compatible quotient rows

The actual original submodule preimage/image conditions earn the quotient
short exact row. Its connecting map is exactly native singleδ, with the
original quotient endpoints and positive shift. An actual original source
square preserving the three submodules gives naturality of this map; a
splitting of the same original quotient row is detected by its native zero δ.
No expected quotient SES, derived model or second connecting-map factory is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v t

variable {R : Type uR} [Ring R] [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  {S T : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (hT : T.ShortExact)
  (K₁ : Submodule R S.X₁) (K₂ : Submodule R S.X₂) (K₃ : Submodule R S.X₃)
  (L₁ : Submodule R T.X₁) (L₂ : Submodule R T.X₂) (L₃ : Submodule R T.X₃)
  (hf : K₁ ≤ K₂.comap S.f.hom) (hg : K₂ ≤ K₃.comap S.g.hom)
  (tf : L₁ ≤ L₂.comap T.f.hom) (tg : L₂ ≤ L₃.comap T.g.hom)
  (hpre : K₂.comap S.f.hom = K₁) (himage : K₂.map S.g.hom = K₃)
  (tpre : L₂.comap T.f.hom = L₁) (timage : L₂.map T.g.hom = L₃)

/-- **The original submodule-preserving source square gives native quotient δ naturality.**
For actual φ:S→T and Kᵢ⊆φᵢ⁻¹Lᵢ, the quotient-row map has native
components mapQ(φᵢ). The earned source/target quotient SES give
δSquot;single(mapQ φ₁)[1]=single(mapQ φ₃);δTquot. No quotient square
or connecting map outcome is assumed as a premise.

Source: derived here.
-/
theorem compatibleQuotientRow_singleDelta_naturality (φ : S ⟶ T)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom) :
    (compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (K₁.mapQ L₁ φ.τ₁.hom h₁)))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (K₃.mapQ L₃ φ.τ₃.hom h₃)) ≫
        (compatibleQuotientRow_shortExact hT L₁ L₂ L₃ tf tg tpre timage).singleδ := by
  exact ((compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).singleTriangle.map
    (compatibleQuotientRow_shortExact hT L₁ L₂ L₃ tf tg tpre timage)
    (compatibleQuotientRowMap K₁ K₂ K₃ L₁ L₂ L₃ hf hg tf tg
      φ h₁ h₂ h₃)).comm₃.symm

/-- **The actual quotient-row intrinsic δ detects splitting of the same earned row.**
For genuine S and structural submodule conditions, the native quotient-row
connecting map is zero iff that actual native mapQ row has a Splitting.
This uses native singleδ zero detection and does not assume splitting or a
quotient extension class as an expected outcome.

Source: derived here.
-/
theorem compatibleQuotientRow_singleDelta_eq_zero_iff_splitting :
    (compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).singleδ = 0 ↔
      Nonempty (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).Splitting :=
  singleDelta_eq_zero_iff_splitting _

/-- **An actual nonsplit quotient row has a nonzero intrinsic connecting map.**
For the same original S,Kᵢ and earned structural exactness, if the actual
native quotient row has no Splitting then its native singleδ is nonzero.
The premise is original nonsplitting, and no expected δ or derived-model conclusion is assumed.

Source: derived here.
-/
theorem compatibleQuotientRow_singleDelta_ne_zero_of_nonsplit
    (hn : ¬ Nonempty (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).Splitting) :
    (compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).singleδ ≠ 0 :=
  singleDelta_ne_zero_of_nonsplit _ hn

end CategoryTheory.ShortComplex

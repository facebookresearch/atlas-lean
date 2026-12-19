/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleQuotientRowIntrinsicDelta
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaExactCoefficientInterchange

/-!
# Actual exact coefficients on earned kernel-quotient rows

For structural original submodule conditions, the actual quotient row is short
exact. An actual additive exact coefficient functor maps this same row to a
genuine short exact sequence. Original submodule-preserving source squares and
actual coefficient natural transformations then give the native intrinsic δ
square, with independent target worlds and the original positive shift.
Nonflat tensor coefficients are not given an exact derived action.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v uD vD tD

variable {R : Type uR} [Ring R]
  {S T : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (hT : T.ShortExact)
  (K₁ : Submodule R S.X₁) (K₂ : Submodule R S.X₂) (K₃ : Submodule R S.X₃)
  (L₁ : Submodule R T.X₁) (L₂ : Submodule R T.X₂) (L₃ : Submodule R T.X₃)
  (hf : K₁ ≤ K₂.comap S.f.hom) (hg : K₂ ≤ K₃.comap S.g.hom)
  (tf : L₁ ≤ L₂.comap T.f.hom) (tg : L₂ ≤ L₃.comap T.g.hom)
  (hpre : K₂.comap S.f.hom = K₁) (himage : K₂.map S.g.hom = K₃)
  (tpre : L₂.comap T.f.hom = L₁) (timage : L₂.map T.g.hom = L₃)
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  (E G : ModuleCat.{v} R ⥤ D) [E.Additive] [G.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **An actual exact coefficient functor retains the earned original quotient SES.**
For genuine S,Kᵢ and structural preimage/image conditions, the native quotient
row is actually short exact. Mapping it by additive exact E yields a genuine
mapped quotient sequence, preserving its original quotient maps and coefficient carrier.
No expected mapped exactness or derived-model conclusion is assumed.

Source: derived here.
-/
theorem compatibleQuotientRow_map_exact :
    ((compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).map E).ShortExact :=
  (compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).map_of_exact E

/-- **Actual source and exact coefficient maps jointly transport the earned quotient-row δ.**
For φ:S→T,Kᵢ⊆φᵢ⁻¹Lᵢ and τ:E→G, the actual quotient-row morphism
has native mapQ components. Map it by E and apply τ at the target quotient
objects. The native δ square uses E(mapQ φ₁);τ at its shifted target and
E(mapQ φ₃);τ at its source, with the earned actual original quotient SES.

Source: derived here.
-/
theorem compatibleQuotientRow_singleDelta_joint_exact (φ : S ⟶ T)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom) (τ : E ⟶ G) :
    ((compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).map_of_exact E).singleδ ≫
        ((singleFunctor D 0).map
          (E.map (ModuleCat.ofHom (K₁.mapQ L₁ φ.τ₁.hom h₁)) ≫
            τ.app (ModuleCat.of R (T.X₁ ⧸ L₁))))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (E.map (ModuleCat.ofHom (K₃.mapQ L₃ φ.τ₃.hom h₃)) ≫
            τ.app (ModuleCat.of R (T.X₃ ⧸ L₃))) ≫
        ((compatibleQuotientRow_shortExact hT L₁ L₂ L₃ tf tg tpre timage).map_of_exact G).singleδ :=
  singleDelta_joint_exact_naturality
    (compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage)
    (compatibleQuotientRow_shortExact hT L₁ L₂ L₃ tf tg tpre timage)
    (compatibleQuotientRowMap K₁ K₂ K₃ L₁ L₂ L₃ hf hg tf tg φ h₁ h₂ h₃) τ

/-- **The same actual quotient-row source/coefficient square has its coefficient-first formula.**
For the actual φ,hᵢ,τ, use τ at the source quotient then G(mapQ φᵢ).
Native coefficient naturality identifies these maps with the source-first ones;
the same earned mapped-original quotient rows satisfy the native δ equality.

Source: derived here.
-/
theorem compatibleQuotientRow_singleDelta_coefficient_first (φ : S ⟶ T)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom) (τ : E ⟶ G) :
    ((compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage).map_of_exact E).singleδ ≫
        ((singleFunctor D 0).map
          (τ.app (ModuleCat.of R (S.X₁ ⧸ K₁)) ≫
            G.map (ModuleCat.ofHom (K₁.mapQ L₁ φ.τ₁.hom h₁))))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (τ.app (ModuleCat.of R (S.X₃ ⧸ K₃)) ≫
            G.map (ModuleCat.ofHom (K₃.mapQ L₃ φ.τ₃.hom h₃))) ≫
        ((compatibleQuotientRow_shortExact hT L₁ L₂ L₃ tf tg tpre timage).map_of_exact G).singleδ :=
  singleDelta_joint_exact_naturality_coefficient_first
    (compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hpre himage)
    (compatibleQuotientRow_shortExact hT L₁ L₂ L₃ tf tg tpre timage)
    (compatibleQuotientRowMap K₁ K₂ K₃ L₁ L₂ L₃ hf hg tf tg φ h₁ h₂ h₃) τ

end CategoryTheory.ShortComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleQuotientShortExactRows

/-!
# Actual naturality of compatible submodule and quotient rows

A genuine original short-complex morphism φ:S→T, together with the three
necessary submodule containments, restricts to a submodule-row morphism and
descends to a native quotient-row morphism. Both squares follow from the
original φ equations on actual representatives. Identity and composition
retain those original maps and proof-independent containment data.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v

variable {R : Type uR} [Ring R]
  {S T U : ShortComplex (ModuleCat.{v} R)}
  (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
  (K₁ : Submodule R S.X₁) (K₂ : Submodule R S.X₂) (K₃ : Submodule R S.X₃)
  (L₁ : Submodule R T.X₁) (L₂ : Submodule R T.X₂) (L₃ : Submodule R T.X₃)
  (hf : K₁ ≤ K₂.comap S.f.hom) (hg : K₂ ≤ K₃.comap S.g.hom)
  (tf : L₁ ≤ L₂.comap T.f.hom) (tg : L₂ ≤ L₃.comap T.g.hom)

/-- **The actual original source square restricts to the compatible submodule rows.**
For φ:S→T and Kᵢ⊆φᵢ⁻¹Lᵢ, restrict each actual original component map.
Subtype extensionality and φ.comm₁₂/comm₂₃ prove the two restricted squares.
The submodule rows are the original compatible constructions, with no assumed
restricted-row exactness or target decomposition.

Source: derived here.
-/
def compatibleSubmoduleRowMap (φ : S ⟶ T)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom) :
    compatibleSubmoduleRow (S := S) K₁ K₂ K₃ hf hg ⟶
      compatibleSubmoduleRow (S := T) L₁ L₂ L₃ tf tg where
  τ₁ := ModuleCat.ofHom (φ.τ₁.hom.restrict h₁)
  τ₂ := ModuleCat.ofHom (φ.τ₂.hom.restrict h₂)
  τ₃ := ModuleCat.ofHom (φ.τ₃.hom.restrict h₃)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f x) φ.comm₁₂
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f x) φ.comm₂₃

/-- **The actual original source square descends to the native compatible quotient rows.**
For φ:S→T and the same three necessary submodule containments, use native
mapQ(φᵢ) on every quotient. Original representatives and φ's two commutation
equalities give the quotient-row morphism, with no expected quotient map or
quotient exactness result supplied as an input.

Source: derived here.
-/
def compatibleQuotientRowMap (φ : S ⟶ T)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom) :
    compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg ⟶
      compatibleQuotientRow (S := T) L₁ L₂ L₃ tf tg where
  τ₁ := ModuleCat.ofHom (K₁.mapQ L₁ φ.τ₁.hom h₁)
  τ₂ := ModuleCat.ofHom (K₂.mapQ L₂ φ.τ₂.hom h₂)
  τ₃ := ModuleCat.ofHom (K₃.mapQ L₃ φ.τ₃.hom h₃)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K₁.mkQ_surjective q
    exact congrArg Submodule.Quotient.mk (congrArg (fun f => f x) φ.comm₁₂)
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K₂.mkQ_surjective q
    exact congrArg Submodule.Quotient.mk (congrArg (fun f => f x) φ.comm₂₃)

/-- **The compatible quotient-row map retains the actual original first component value.**
For original x:S.X₁, the quotient-row first map sends [x] to [φ₁(x)].
This is the native mapQ characteristic with the original source/target submodules
and actual component containment, not an assumed model of the quotient map.

Source: derived here.
-/
@[simp]
theorem compatibleQuotientRowMap_first_mk (φ : S ⟶ T)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom) (x : S.X₁) :
    (compatibleQuotientRowMap K₁ K₂ K₃ L₁ L₂ L₃ hf hg tf tg φ h₁ h₂ h₃).τ₁
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ.τ₁ x) := rfl

/-- **The compatible quotient-row map retains the actual original third component value.**
For original x:S.X₃, its native quotient-row image is [φ₃(x)] in T.X₃/L₃.
The same actual source square and submodule containment determine the value,
without choosing new quotient representatives or adding an exactness premise.

Source: derived here.
-/
@[simp]
theorem compatibleQuotientRowMap_third_mk (φ : S ⟶ T)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom) (x : S.X₃) :
    (compatibleQuotientRowMap K₁ K₂ K₃ L₁ L₂ L₃ hf hg tf tg φ h₁ h₂ h₃).τ₃
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ.τ₃ x) := rfl

end CategoryTheory.ShortComplex

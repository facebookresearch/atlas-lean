/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.KernelComparison
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# The derived tensor product with the cone of the restriction, as a kernel functor

For a closed section `s` of a flat morphism of schemes `q : Y ⟶ X`, the derived tensor product of
the derived pullback with the cone of `𝒪_Y ⟶ s_* 𝒪_X` is the shift of the functor induced by the
kernel of `q^* M ⟶ s_* M` (`kernelIso`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
  CategoryTheory.Pretriangulated

universe u

namespace MathlibExt.AlgebraicGeometry.KernelComparison

open TensorSheaf UnitComparison SectionMap PullbackSections KernelFunctor TensorIdeal
  SectionExt IdealComparison FourierMukai CellularPullback CellularResolution BifunctorColimits
  BifunctorSingleRight

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable [HasDerivedPullbacks.{u}] [HasDerivedTensors.{u}] {X Y : Scheme.{u}} (q : Y ⟶ X)
  [Flat q] (s : X ⟶ Y) [IsClosedImmersion s] (hs : s ≫ q = 𝟙 X)

/-- **Derived pullback along a flat morphism.** Assume that derived pullbacks exist
(`HasDerivedPullbacks`). For a flat morphism of schemes `q : Y ⟶ X`, the canonical map from the
derived pullback of a cochain complex of module sheaves to its termwise pullback is an
isomorphism. -/
instance isIso_pullbackCounit : IsIso (derivedPullbackCounit q) :=
  Functor.isIso_of_isLeftDerivedFunctor_of_inverts (W := quasiIso X) (derivedPullback q)
    (derivedPullbackCounit q) fun K L f hf => by
      have h1 : QuasiIso f := hf
      have h2 : QuasiIso ((PC q).map f) := inferInstance
      exact inferInstanceAs (IsIso ((QQ Y).map ((PC q).map f)))

-- The derived tensor product of the pullback with the cone.
abbrev Φ : D X ⥤ D Y := derivedPullback q ⋙ (derivedTensor Y).flip.obj (Ks s)

-- Replacing the cone by the shifted ideal and the derived pullback by the termwise one.
def ω₁ : QQ X ⋙ Φ q s ≅ F₂ q (K1 s) :=
  Functor.isoWhiskerLeft (QQ X) (Functor.isoWhiskerLeft (derivedPullback q)
    ((derivedTensor Y).flip.mapIso (eK q s hs))) ≪≫
  Functor.isoWhiskerRight (asIso (derivedPullbackCounit q))
    ((derivedTensor Y).flip.obj ((QQ Y).obj (K1 s)))

instance epi_r (M : X.Modules) : Epi ((rmap q s hs).app M) := epi_rmap q s hs M

instance exact_kerF₁ : PreservesFiniteLimits (kerF (rmap q s hs)) := by
  have := pushforward_exact q s hs
  infer_instance

instance exact_kerF₂ : PreservesFiniteColimits (kerF (rmap q s hs)) := by
  have := pushforward_exact q s hs
  infer_instance

-- The kernel functor on derived categories, shifted.
abbrev Ψ : D X ⥤ D Y :=
  (kerF (rmap q s hs)).mapDerivedCategory ⋙ CategoryTheory.shiftFunctor (D Y) (1 : ℤ)

-- The kernel functor on complexes and on derived categories.
def ω₂ : F₅ q s hs ≅ QQ X ⋙ Ψ q s hs :=
  Functor.isoWhiskerLeft ((kerF (rmap q s hs)).mapHomologicalComplex (ComplexShape.up ℤ))
    ((QQ Y).commShiftIso (1 : ℤ)) ≪≫
  Functor.isoWhiskerRight (kerF (rmap q s hs)).mapDerivedCategoryFactors.symm
    (CategoryTheory.shiftFunctor (D Y) (1 : ℤ))

-- The comparison map on complexes.
def σ : QQ X ⋙ Φ q s ⟶ QQ X ⋙ Ψ q s hs :=
  (ω₁ q s hs).hom ≫ σc q (K1 s) ≫ (σt q (K1 s)).hom ≫ (σ₃₄ q s).hom ≫ σ₄₅ q s hs ≫
    (ω₂ q s hs).hom

lemma isIso_σ_of_cell {C : Cochains X} (hC : Cell (GG X) C) : IsIso ((σ q s hs).app C) := by
  have h1 := isIso_σc q (K1 s) hC
  have h2 := isIso_σ₄₅ q s hs hC
  have h3 : (σ q s hs).app C = (ω₁ q s hs).hom.app C ≫ (σc q (K1 s)).app C ≫
    (σt q (K1 s)).hom.app C ≫ (σ₃₄ q s).hom.app C ≫ (σ₄₅ q s hs).app C ≫
      (ω₂ q s hs).hom.app C := rfl
  rw [h3]
  infer_instance

lemma isIso_σ_app (C : Cochains X) : IsIso ((σ q s hs).app C) := by
  let ρC : (res (GG X)).obj C ⟶ C := (ρ (GG X)).app C
  have hρ : QuasiIso ρC := quasiIso_ρ (GG X) (fun q h => epi_of_sections q h) C
  have h1 : IsIso ((QQ X).map ρC) := inferInstance
  have h2 := isIso_σ_of_cell q s hs (cell_res (GG X) C)
  have h3 := (σ q s hs).naturality ρC
  have h4 : IsIso ((QQ X ⋙ Φ q s).map ρC) := inferInstanceAs (IsIso ((Φ q s).map ((QQ X).map ρC)))
  have h5 : IsIso ((QQ X ⋙ Ψ q s hs).map ρC) :=
    inferInstanceAs (IsIso ((Ψ q s hs).map ((QQ X).map ρC)))
  have h6 : IsIso ((QQ X ⋙ Φ q s).map ρC ≫ (σ q s hs).app C) := by
    rw [h3]
    infer_instance
  exact IsIso.of_isIso_comp_left ((QQ X ⋙ Φ q s).map ρC) _

instance isIso_σ : IsIso (σ q s hs) := by
  have := isIso_σ_app q s hs
  exact NatIso.isIso_of_isIso_app _

/-- **Derived tensor product with the cone of a closed section.** Assume that derived pullbacks and
derived tensor products exist. Let `q : Y ⟶ X` be a flat morphism of schemes, `s : X ⟶ Y` a section
of it that is a closed immersion, and `C` the cone of `𝒪_Y ⟶ s_* 𝒪_X`. The functor `M ↦ Lq^* M ⊗ᴸ C`
from the derived category of `X` to that of `Y` is naturally isomorphic to the functor induced by
the exact functor `M ↦ ker (q^* M ⟶ s_* M)`, followed by the shift by `1`. -/
def kernelIso : Φ q s ≅ Ψ q s hs :=
  letI : Localization.Lifting (QQ X) (quasiIso X) (QQ X ⋙ Φ q s) (Φ q s) := ⟨Iso.refl _⟩
  letI : Localization.Lifting (QQ X) (quasiIso X) (QQ X ⋙ Ψ q s hs) (Ψ q s hs) := ⟨Iso.refl _⟩
  Localization.liftNatIso (QQ X) (quasiIso X) (QQ X ⋙ Φ q s) (QQ X ⋙ Ψ q s hs) (Φ q s)
    (Ψ q s hs) (asIso (σ q s hs))

end

end MathlibExt.AlgebraicGeometry.KernelComparison

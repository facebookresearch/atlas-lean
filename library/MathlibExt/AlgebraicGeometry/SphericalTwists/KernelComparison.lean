/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.IdealComparison
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CellularPullback
public import MathlibExt.Algebra.Homology.BifunctorSingleRight
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Derived tensor product with the cone of the restriction to a closed section

For a closed section `s` of a morphism of schemes `q : Y ⟶ X`, the cone of `𝒪_Y ⟶ s_* 𝒪_X` is the
shift of the ideal sheaf of the section (`nonempty_eK`). For complexes of module sheaves on `X`, the
file defines the natural maps relating the derived tensor product of the pullback with the shifted
ideal sheaf to the shifted kernel of `q^* M ⟶ s_* M` (`σc`, `σt`, `σ₃₄`, `σ₄₅`).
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

variable {X Y : Scheme.{u}} (q : Y ⟶ X) (s : X ⟶ Y) (hs : s ≫ q = 𝟙 X)

include hs in
/-- **Restriction of functions to a closed section.** Let `q : Y ⟶ X` be a morphism of schemes and
`s : X ⟶ Y` a section of it that is a closed immersion. The map `𝒪_Y ⟶ s_* 𝒪_X` is an epimorphism of
module sheaves. -/
lemma epi_eS [IsClosedImmersion s] : Epi (eS s) := by
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun W t z hz => ?_
  change Γ(X, s ⁻¹ᵁ W) at t
  by_cases hzs : z ∈ Set.range s
  · obtain ⟨x, rfl⟩ := hzs
    have hx : q (s x) = x := by
      rw [← Scheme.Hom.comp_apply, hs]
      rfl
    refine ⟨W ⊓ q ⁻¹ᵁ (s ⁻¹ᵁ W), inf_le_left, ⟨hz, ?_⟩,
      q.appLE (s ⁻¹ᵁ W) (W ⊓ q ⁻¹ᵁ (s ⁻¹ᵁ W)) inf_le_right t, ?_⟩
    · change q (s x) ∈ s ⁻¹ᵁ W
      rw [hx]
      exact hz
    · exact congr($(appLE_app q s hs (W₂ := W ⊓ q ⁻¹ᵁ (s ⁻¹ᵁ W)) inf_le_right) t)
  · exact ⟨W ⊓ offO s, inf_le_left, ⟨hz, hzs⟩, 0,
      eq_of_forall_notMem (OO X) (notMem_pre_offO s inf_le_right) _ _⟩

-- The short exact sequence of the ideal of a closed section.
def idSC : ShortComplex Y.Modules := ShortComplex.mk (ιS s) (eS s) (kernel.condition _)

include hs in
lemma idSC_exact [IsClosedImmersion s] : (idSC s).ShortExact :=
  { exact := ShortComplex.exact_kernel (eS s)
    mono_f := inferInstanceAs (Mono (kernel.ι (eS s)))
    epi_g := epi_eS q s hs }

-- The cone of the restriction of functions.
def Ks : D Y := DerivedCategory.Q.obj (CochainComplex.mappingCone
  ((CochainComplex.singleFunctor Y.Modules 0).map (eS s)))

-- The shifted ideal.
def K1 : Cochains Y := (sg (IS s))⟦(1 : ℤ)⟧

include hs in
/-- **Cone of the restriction of functions to a closed section.** Let `q : Y ⟶ X` be a morphism of
schemes and `s : X ⟶ Y` a section of it that is a closed immersion. In the derived category of
module sheaves on `Y`, the cone of `𝒪_Y ⟶ s_* 𝒪_X` is isomorphic to the shift by `1` of the kernel
of this map. -/
lemma nonempty_eK [IsClosedImmersion s] : Nonempty (Ks s ≅ DerivedCategory.Q.obj (K1 s)) := by
  let S := (idSC s).map (CochainComplex.singleFunctor Y.Modules 0)
  have hS : S.ShortExact := (idSC_exact q s hs).map_of_exact _
  let T₁ := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle S.g)
  have hT₁ : T₁ ∈ distTriang (D Y) := by
    rw [DerivedCategory.mem_distTriang_iff]
    exact ⟨_, _, S.g, ⟨Iso.refl _⟩⟩
  let T₂ := (DerivedCategory.triangleOfSES hS).rotate
  have hT₂ : T₂ ∈ distTriang (D Y) :=
    rot_of_distTriang _ (DerivedCategory.triangleOfSES_distinguished hS)
  let e : T₁ ≅ T₂ := isoTriangleOfIso₁₂ T₁ T₂ hT₁ hT₂ (Iso.refl _) (Iso.refl _) (by
    change DerivedCategory.Q.map S.g ≫ 𝟙 _ = 𝟙 _ ≫ DerivedCategory.Q.map S.g
    rw [Category.comp_id, Category.id_comp])
  exact ⟨Triangle.π₃.mapIso e ≪≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).symm.app S.X₁⟩

-- The chosen isomorphism.
def eK [IsClosedImmersion s] : Ks s ≅ DerivedCategory.Q.obj (K1 s) := (nonempty_eK q s hs).some

-- The localization functor.
abbrev QQ (Y : Scheme.{u}) : Cochains Y ⥤ D Y := DerivedCategory.Q

-- Termwise pullback.
abbrev PC : Cochains X ⥤ Cochains Y :=
  (Scheme.Modules.pullback q).mapHomologicalComplex (ComplexShape.up ℤ)

section Tensor

variable [HasDerivedTensors.{u}]

-- The derived tensor product with a fixed complex, on complexes.
def F₂ (B : Cochains Y) : Cochains X ⥤ D Y :=
  PC q ⋙ DerivedCategory.Q ⋙ (derivedTensor Y).flip.obj (DerivedCategory.Q.obj B)

-- The tensor product with a fixed complex, on complexes.
def F₃ (B : Cochains Y) : Cochains X ⥤ D Y := PC q ⋙ T₁ (tB Y) B ⋙ DerivedCategory.Q

-- The comparison of the derived and the ordinary tensor product, before sheafification.
def σc (B : Cochains Y) : F₂ q B ⟶ PC q ⋙ Prod.sectL (Cochains Y) B ⋙ tensorSource Y :=
  Functor.whiskerLeft (PC q) ((sectIso (QQ Y) (QQ Y) (derivedTensorUncurried Y) B).hom ≫
    Functor.whiskerLeft (Prod.sectL (Cochains Y) B) (derivedTensorCounit Y))

-- The comparison of the two ordinary tensor products.
def σt (B : Cochains Y) : PC q ⋙ Prod.sectL (Cochains Y) B ⋙ tensorSource Y ≅ F₃ q B :=
  Functor.isoWhiskerLeft (PC q) (Functor.isoWhiskerRight (cmpSNat Y B) (QQ Y))

lemma isIso_σc (B : Cochains Y) {C : Cochains X} (hC : Cell (GG X) C) :
    IsIso ((σc q B).app C) := by
  have h1 : IsIso ((derivedTensorCounit Y).app ((PC q).obj C, B)) :=
    isIso_counit_of_cell Y (cell_pullback q hC) B
  have h2 : (σc q B).app C = 𝟙 _ ≫ (derivedTensorCounit Y).app ((PC q).obj C, B) := rfl
  rw [h2, Category.id_comp]
  exact h1

end Tensor

-- The shifted termwise tensor product with the ideal.
def F₄ : Cochains X ⥤ D Y :=
  PC q ⋙ (((tB Y).flip.obj (IS s)).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
    CategoryTheory.shiftFunctor (Cochains Y) (1 : ℤ) ⋙ DerivedCategory.Q

-- The comparison of the tensor product with the shifted ideal and the shifted termwise tensor
-- product.
def σ₃₄ : F₃ q (K1 s) ≅ F₄ q s :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (PC q) (shNat (tB Y) (IS s) 1)) (QQ Y)

-- The kernel functor on complexes, shifted.
def F₅ : Cochains X ⥤ D Y :=
  (kerF (rmap q s hs)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    CategoryTheory.shiftFunctor (Cochains Y) (1 : ℤ) ⋙ DerivedCategory.Q

-- The comparison on complexes.
def kC : PC q ⋙ ((tB Y).flip.obj (IS s)).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    (kerF (rmap q s hs)).mapHomologicalComplex (ComplexShape.up ℤ) where
  app C :=
    { f := fun n => kM q s hs (C.X n)
      comm' := fun i j _ => (kM_naturality q s hs (C.d i j)).symm }
  naturality C C' f := by
    ext n : 1
    exact kM_naturality q s hs (f.f n)

-- The comparison with the kernel functor.
def σ₄₅ : F₄ q s ⟶ F₅ q s hs :=
  Functor.whiskerRight (kC q s hs) (CategoryTheory.shiftFunctor (Cochains Y) (1 : ℤ) ⋙
    DerivedCategory.Q)

lemma isIso_σ₄₅ [IsClosedImmersion s] {C : Cochains X} (hC : Cell (GG X) C) :
    IsIso ((σ₄₅ q s hs).app C) := by
  have h1 : ∀ n, IsIso (((kC q s hs).app C).f n) := fun n => by
    have h2 : PreservesFiniteLimits ((tB Y).obj (NN q (C.X n))) :=
      CellularFlat.flat_of_cell (tB Y) (cell_pullback q hC) n
    exact isIso_kM q s hs (C.X n)
  have h3 : IsIso ((kC q s hs).app C) := HomologicalComplex.Hom.isIso_of_components _
  exact inferInstanceAs (IsIso ((CategoryTheory.shiftFunctor (Cochains Y) (1 : ℤ) ⋙
    DerivedCategory.Q).map ((kC q s hs).app C)))

end

end MathlibExt.AlgebraicGeometry.KernelComparison

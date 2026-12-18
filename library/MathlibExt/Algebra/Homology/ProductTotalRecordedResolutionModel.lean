/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalFinitePrefixResolution
public import MathlibExt.Algebra.Homology.ProductTotalSuccessorPrefixCone
public import MathlibExt.Algebra.Homology.SequentialCochainMilnorCriterion

/-!
# The original product-total augmentation from recorded homology resolutions

The actual nonempty-prefix cone retains the original product total.
Its bonding maps have degreewise sections constructed from the original
prefix zero extensions. The recorded resolutions give the actual
homology Mono and zero-cokernel equations, so the proved native Milnor
criterion applies. An earned comparison with the chosen limit retains
the original augmentation map.

Exact countable products are explicitly required in the original
category. No Gamma exactness or bound on the original complex is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg
local notation "pr" N => countableProductPrefixProjection K X χ b a hr N
local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)

/-- The actual original total augmentation is a quasi-isomorphism under the stated
original-category product hypotheses and literal recorded homology-resolution data. -/
theorem productTotalRowZeroCoaugmentation_quasiIso_of_recordedResolutions
    (A : ChainComplex Cᵒᵖ ℤ) (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)
    (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
    (hR : ∀ q : ℤ, (R q).complex = B q)
    (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
    (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
    (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q) :
    QuasiIso ((unopFunctor C (.down ℤ)).map
      (rowZeroTotalAugmentationToOriginal M A α w).op) := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  let σ := (show Monotone (fun n : ℕ => n + 1) from
    fun _ _ h => Nat.add_le_add_right h 1).functor.op
  let T : ℕᵒᵖ ⥤ CochainComplex C ℤ :=
    σ ⋙ (naturalIntegerCutoffs ⋙ productTotalNativePrefixFunctor M hneg)
  let c : Cone T :=
    ((productTotalNativePrefixCone M hneg).whisker naturalIntegerCutoffs).whisker σ
  let hc : IsLimit c := productTotalNaturalSuccessorPrefixConeIsLimit M hneg
  let u := (unopFunctor C (.down ℤ)).map (rowZeroTotalAugmentationToOriginal M A α w).op
  let t := c.extend u
  letI : HasLimit T := { exists_limit := ⟨⟨c, hc⟩⟩ }
  have hleg (N : ℕ) : c.π.app (op N) = pr (N + 1) := by
    ext i
    exact productTotalNaturalSuccessorPrefixCone_projection_f M hneg N i
  have hmap (N : ℕ) : T.map (homOfLE (Nat.le_succ N)).op =
      countableProductPrefixRestriction K X χ b a hr
        (N + 1) (N + 2) (Nat.le_succ (N + 1)) := by
    rfl
  let s (N : ℕ) (i : ℤ) : (T.obj (op N)).X i ⟶ (T.obj (op (N + 1))).X i :=
    productPrefixSection K X χ (N + 1) i ≫ (c.π.app (op (N + 1))).f i
  have hs (N : ℕ) (i : ℤ) : s N i ≫ (T.map (homOfLE (Nat.le_succ N)).op).f i = 𝟙 _ := by
    have h := (c.π.naturality ((homOfLE (Nat.le_succ N)).op)).symm
    change c.π.app (op (N + 1)) ≫ T.map (homOfLE (Nat.le_succ N)).op =
      𝟙 K ≫ c.π.app (op N) at h
    rw [Category.id_comp] at h
    change (productPrefixSection K X χ (N + 1) i ≫
      (c.π.app (op (N + 1))).f i) ≫ (T.map (homOfLE (Nat.le_succ N)).op).f i = 𝟙 _
    rw [Category.assoc, ← comp_f, h, hleg]
    exact productPrefixSection_projection K X χ (N + 1) i
  have hMono (i : ℤ) (N : ℕ) : Mono (homologyMap (t.π.app (op N)) i) := by
    change Mono (homologyMap (u ≫ c.π.app (op N)) i)
    rw [hleg]
    exact (productTotalNativePrefix_recordedResolution_mono_and_zero M hneg A α w
      R hR π hπ hzero N i).1
  have hZero (i : ℤ) (N : ℕ) :
      homologyMap (T.map (homOfLE (Nat.le_succ N)).op) i ≫
        cokernel.π (homologyMap (t.π.app (op N)) i) = 0 := by
    change homologyMap (T.map (homOfLE (Nat.le_succ N)).op) i ≫
      cokernel.π (homologyMap (u ≫ c.π.app (op N)) i) = 0
    rw [hmap, hleg]
    exact (productTotalNativePrefix_recordedResolution_mono_and_zero M hneg A α w
      R hR π hπ hzero N i).2
  exact HomologicalComplex.sequentialCochainOriginalCoaugmentation_quasiIso_of_constantImage
    (T := T) (K := A.unop) (s := s) (hs := hs) (c := c) (hc := hc) (u := u)
    hMono hZero

end HomologicalComplex₂

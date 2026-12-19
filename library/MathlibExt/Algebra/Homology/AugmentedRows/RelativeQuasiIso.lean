/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.HomologyComparison
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Quasi-isomorphisms of compatible augmentation squares

The augmented-total and cofiber maps of a compatible square are
conjugate by the signed chain isomorphisms. In each degree their
homology maps are likewise isomorphic as arrows. Thus either map is a
quasi-isomorphism exactly when the other is.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [CategoryWithHomology C]
  {P Q : ChainComplex (ChainComplex C ℤ) ℕ}
  {A B : ChainComplex C ℤ}
  {ε : P.X 0 ⟶ A} {δ : Q.X 0 ⟶ B}
  {hε : P.d 1 0 ≫ ε = 0} {hδ : Q.d 1 0 ≫ δ = 0}
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [(originalBicomplex Q).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal Q).X (n - 1)) (B.X n)]

/-- The augmented-total and cofiber maps are isomorphic in the arrow category. -/
def comparisonArrowIso (u : P ⟶ Q) (v : A ⟶ B) (w : u.f 0 ≫ δ = ε ≫ v) :
    Arrow.mk (augmentedTotalMap (hε := hε) (hδ := hδ) u v w) ≅
      Arrow.mk (cofiberMap (hε := hε) (hδ := hδ) u v w) :=
  Arrow.isoMk (chainIso P A ε hε) (chainIso Q B δ hδ)
    (chainIso_hom_naturality u v w).symm

/-- The two homology maps are isomorphic as arrows in every degree. -/
def comparisonHomologyArrowIso (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    Arrow.mk (HomologicalComplex.homologyMap
      (augmentedTotalMap (hε := hε) (hδ := hδ) u v w) n) ≅
        Arrow.mk (HomologicalComplex.homologyMap
          (cofiberMap (hε := hε) (hδ := hδ) u v w) n) :=
  Arrow.isoMk (homologyIso P A ε hε n) (homologyIso Q B δ hδ n)
    (homologyIso_hom_naturality u v w n).symm

/-- The compatible maps are quasi-isomorphisms at the same individual degrees. -/
theorem quasiIsoAt_augmentedTotalMap_iff (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    HomologicalComplex.QuasiIsoAt (augmentedTotalMap (hε := hε) (hδ := hδ) u v w) n ↔
      HomologicalComplex.QuasiIsoAt (cofiberMap (hε := hε) (hδ := hδ) u v w) n := by
  rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap,
    HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
  exact (MorphismProperty.isomorphisms C).arrow_mk_iso_iff
    (comparisonHomologyArrowIso u v w n)

/-- The compatible augmented-total map is a quasi-isomorphism exactly when its cofiber map is. -/
theorem quasiIso_augmentedTotalMap_iff (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    HomologicalComplex.QuasiIso (augmentedTotalMap (hε := hε) (hδ := hδ) u v w) ↔
      HomologicalComplex.QuasiIso (cofiberMap (hε := hε) (hδ := hδ) u v w) := by
  rw [HomologicalComplex.quasiIso_iff, HomologicalComplex.quasiIso_iff]
  exact forall_congr' (fun n => quasiIsoAt_augmentedTotalMap_iff u v w n)

end HomologicalComplex₂.NatRowAugmentation

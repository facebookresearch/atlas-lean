/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import MathlibExt.Algebra.Homology.FirstQuadrantFirstPage
import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationRestrictionNaturality
meta import Lean.Elab.Tactic.Omega

/-!
# First-page and boundary clients for the complete horizontal filtration

The four cells in bidegrees {0,1} × {0,1} are copies of ℚ, with identity horizontal
and vertical differentials from degree one to degree zero; all other cells are zero.
The first-page formula includes column zero because its lower cut is −1.
The cut-zero stage is nevertheless nonzero, and the cut-one stage already contains
every summand of total degree one.

The boundary probes distinguish absence of an outgoing differential at (0,0) on page
one from the actual outgoing shape at (1,0). The upper support probe uses page two:
every bidegree has an incoming page-one shape. Generic clients also retain the
independent category universes of the filtration functors and restriction isomorphisms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open scoped ZeroObject

namespace HomologicalComplex₂

private abbrev canonicalCompletedStage {D : Type*} [Category* D] [Preadditive D] [HasZeroObject
  D] [HasFiniteCoproducts D]
    (K : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (i : EInt) :=
      K.partialTotalEIntFiltration.obj i

end HomologicalComplex₂

namespace FirstQuadrantSpectralSequenceTests

private abbrev Q := ModuleCat.of ℚ ℚ

private abbrev cells : ℕ → ModuleCat ℚ
  | 0 => Q
  | 1 => Q
  | _ + 2 => 0

private def vertical : ∀ n : ℕ, cells (n + 1) ⟶ cells n
  | 0 => 𝟙 Q
  | _ + 1 => 0

private lemma vertical_sq (n : ℕ) : vertical (n + 1) ≫ vertical n = 0 := by
  change (0 : cells (n + 2) ⟶ cells (n + 1)) ≫ vertical n = 0
  exact zero_comp

private abbrev row : ChainComplex (ModuleCat ℚ) ℕ :=
  ChainComplex.of cells vertical vertical_sq

private abbrev rows : ℕ → ChainComplex (ModuleCat ℚ) ℕ
  | 0 => row
  | 1 => row
  | _ + 2 => 0

private def horizontal : ∀ n : ℕ, rows (n + 1) ⟶ rows n
  | 0 => 𝟙 row
  | _ + 1 => 0

private lemma horizontal_sq (n : ℕ) : horizontal (n + 1) ≫ horizontal n = 0 := by
  change (0 : rows (n + 2) ⟶ rows (n + 1)) ≫ horizontal n = 0
  exact zero_comp

private abbrev square : HomologicalComplex₂ (ModuleCat ℚ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) :=
  ChainComplex.of rows horizontal horizontal_sq

private lemma vertical_identity : (square.X 1).d 1 0 = 𝟙 Q :=
  ChainComplex.of_d cells vertical 0

private lemma horizontal_identity : square.d 1 0 = 𝟙 row :=
  ChainComplex.of_d rows horizontal 0

example : (square.X 1).d 1 0 ≠ 0 := by
  intro h
  rw [vertical_identity] at h
  have hv := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) h
  exact one_ne_zero (show (1 : ℚ) = 0 from hv)

example : (square.d 1 0).f 1 ≠ 0 := by
  intro h
  rw [horizontal_identity] at h
  have hv := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) h
  exact one_ne_zero (show (1 : ℚ) = 0 from hv)

example : (partialTotalSpectralObject square).HasSpectralSequence
    CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat :=
  inferInstance

example (q : ℕ) :
    (((partialTotalSpectralObject square).spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page 1).X (0, q) ≅
      horizontalFirstPageRelativeHomology square 0 q :=
  horizontalFirstPageXIso square 0 q

example :
    (((partialTotalSpectralObject square).spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page 1).X (1, 1) ≅
      horizontalFirstPageRelativeHomology square 1 1 :=
  horizontalFirstPageXIso square 1 1

example : horizontalFirstPageLowerIndex 0 = ((-1 : ℤ) : EInt) := rfl

example : IsZero ((horizontalCompleteFiltrationCochainDiagram square).obj
    (horizontalFirstPageLowerIndex 0)) := by
  rw [show horizontalFirstPageLowerIndex 0 = ((-1 : ℤ) : EInt) from rfl]
  exact isZero_partialTotalCochainFiltration_obj_of_neg
    square (-1) (by decide)

example : IsIso ((partialTotalEIntFiltrationι square ((1 : ℤ) : EInt)).f 1) :=
  partialTotalEIntFiltrationι_f_isIso_of_nonneg square 1 (by decide) 1 (by decide)

example : IsZero (((partialTotalSpectralObject square).H 1).obj
    (ComposableArrows.mk₁ (homOfLE
      (CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat.i₀_le
        1 2 (0, 0) rfl (by decide))))) := by
  apply partialTotalSpectralObject_isZero_i₀_le square
    1 2 (0, 0) _ 1 rfl rfl (by decide)
  intro pq h
  simp only [ComplexShape.spectralSequenceNat_rel_iff] at h
  omega

example : IsZero (((partialTotalSpectralObject square).H (-1)).obj
    (ComposableArrows.mk₁ (homOfLE
      (CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat.i₃_le
        2 3 (0, 0) rfl (by decide))))) := by
  apply partialTotalSpectralObject_isZero_i₃_le square
    2 3 (0, 0) _ (-1) rfl rfl (by decide)
  intro pq h
  simp only [ComplexShape.spectralSequenceNat_rel_iff] at h
  omega

example : ¬ (∀ pq : ℕ × ℕ,
    ¬ (ComplexShape.spectralSequenceNat ⟨-1, 0⟩).Rel (1, 0) pq) := by
  intro h
  apply h (0, 0)
  simp only [ComplexShape.spectralSequenceNat_rel_iff]
  constructor <;> omega

example (p q : ℕ) : ∃ pq : ℕ × ℕ,
    (ComplexShape.spectralSequenceNat ⟨-1, 0⟩).Rel pq (p, q) := by
  refine ⟨(p + 1, q), ?_⟩
  simp only [ComplexShape.spectralSequenceNat_rel_iff]
  constructor <;> omega

private def totalZeroRecover : (square.total (ComplexShape.down ℕ)).X 0 ⟶ Q :=
  square.totalDesc (fun p q h => by
    change p + q = 0 at h
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    exact 𝟙 Q)

private lemma totalZeroRecover_ι :
    square.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl ≫ totalZeroRecover = 𝟙 Q := by
  exact square.ι_totalDesc _ 0 0 rfl

example : ¬ IsZero (canonicalCompletedStage square ((0 : ℤ) : EInt)) := by
  intro hz
  let e := partialTotalEIntFiltrationXIsoOfLE square 0 (by decide) 0 (by decide)
  have hzX := (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) 0).map_isZero hz
  have hzT : IsZero ((square.total (ComplexShape.down ℕ)).X 0) :=
    IsZero.of_iso hzX e.symm
  have hi : square.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl = 0 :=
    hzT.eq_of_tgt _ _
  have hid : (𝟙 Q) = 0 := by
    calc
      𝟙 Q = square.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl ≫ totalZeroRecover :=
        totalZeroRecover_ι.symm
      _ = 0 := by rw [hi, zero_comp]
  have hv := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hid
  exact one_ne_zero (show (1 : ℚ) = 0 from hv)

section Generic

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  {K L M : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

example : (horizontalCompleteTotalFilteredObjectFunctor (C := C)).map (𝟙 K) = 𝟙 _ :=
  (horizontalCompleteTotalFilteredObjectFunctor (C := C)).map_id K

example (f : K ⟶ L) (g : L ⟶ M) :
    (horizontalCompleteTotalFilteredObjectFunctor (C := C)).map (f ≫ g) =
      (horizontalCompleteTotalFilteredObjectFunctor (C := C)).map f ≫
        (horizontalCompleteTotalFilteredObjectFunctor (C := C)).map g :=
  (horizontalCompleteTotalFilteredObjectFunctor (C := C)).map_comp f g

example (f : K ⟶ L) :
    ((horizontalCompleteTotalFilteredObjectFunctor (C := C)).map f).hom =
      total.map f (ComplexShape.down ℕ) :=
  horizontalCompleteTotalFilteredObjectFunctor_map_hom f

example (f : K ⟶ L) (i : EInt) :
    ((horizontalCompleteTotalFilteredObjectFunctor (C := C)).map f).natTrans.app i =
      horizontalCompleteFilteredTotalComplexMapOfBicomplex f i :=
  horizontalCompleteTotalFilteredObjectFunctor_map_natTrans_app f i

example :
    (horizontalCompleteTotalFiltrationNatRestrictionDiagramFunctor (C := C)).map (𝟙 K) =
      𝟙 _ :=
  (horizontalCompleteTotalFiltrationNatRestrictionDiagramFunctor (C := C)).map_id K

example (f : K ⟶ L) (g : L ⟶ M) :
    (horizontalTotalFiltrationDiagramFunctor (C := C)).map (f ≫ g) =
      (horizontalTotalFiltrationDiagramFunctor (C := C)).map f ≫
        (horizontalTotalFiltrationDiagramFunctor (C := C)).map g :=
  (horizontalTotalFiltrationDiagramFunctor (C := C)).map_comp f g

example :
    (horizontalCompleteTotalFiltrationNatRestrictionNatIso (C := C)).hom.app K =
      (horizontalCompleteTotalFiltrationNatRestrictionIso K).hom :=
  horizontalCompleteTotalFiltrationNatRestrictionNatIso_hom_app K

example (n : ℕ) :
    ((horizontalCompleteTotalFiltrationNatRestrictionNatIso (C := C)).hom.app K).app n =
      (horizontalCompleteFilteredTotalComplexFiniteIso K
        (n : ℤ) (Int.natCast_nonneg n)).hom :=
  horizontalCompleteTotalFiltrationNatRestrictionNatIso_hom_app_app K n

example (f : K ⟶ L) (n : ℕ) :
    ((horizontalCompleteTotalFiltrationNatRestrictionDiagramFunctor (C := C)).map f).app n ≫
        ((horizontalCompleteTotalFiltrationNatRestrictionNatIso (C := C)).hom.app L).app n =
      ((horizontalCompleteTotalFiltrationNatRestrictionNatIso (C := C)).hom.app K).app n ≫
        ((horizontalTotalFiltrationDiagramFunctor (C := C)).map f).app n := by
  simpa only [NatTrans.comp_app] using
    CategoryTheory.congr_app
      ((horizontalCompleteTotalFiltrationNatRestrictionNatIso (C := C)).hom.naturality f) n

end Generic

end FirstQuadrantSpectralSequenceTests

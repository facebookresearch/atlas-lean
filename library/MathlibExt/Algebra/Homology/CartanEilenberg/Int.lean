/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Avocado
-/

module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex

/-!
# Cartan--Eilenberg resolutions on the full integer grid

The first index is the original chain degree; the second is the nonnegative
resolution degree, represented on the full integer grid. The model records
the original augmentation and actual projective resolutions of horizontal
boundaries and homology, including the equality of their augmentations.

The existing natural-number-indexed nested-horseshoe construction remains a
separate construction API. This full-index model preserves the data of
Weibel's Definition 5.7.1 without choosing a resolution or a total complex.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Horizontal boundary kernels with the actual vertical maps, restricted to
nonnegative resolution degrees. -/
def hBoundaries
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : ChainComplex C ℕ :=
  ChainComplex.of (fun q : ℕ => ((P.flip).X (q : ℤ)).boundaries p)
    (fun q : ℕ => boundariesMap ((P.flip).d (((q + 1 : ℕ) : ℤ)) (q : ℤ)) p)
    (fun q : ℕ => by
      rw [← boundariesMap_comp, HomologicalComplex.d_comp_d, boundariesMap_zero])

/-- Horizontal native cycles with the actual vertical maps. -/
def hCycles
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : ChainComplex C ℕ :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).obj
    (((cyclesFunctor C (ComplexShape.down ℤ) p).mapHomologicalComplex
      (ComplexShape.down ℤ)).obj P.flip)

/-- Horizontal native homology with the actual vertical maps. -/
def hHomologyCx
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : ChainComplex C ℕ :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).obj
    (P.flip.verticalHomologyComplexOfShapes p)

/-- The original column, restricted to nonnegative resolution degrees. -/
def colCx
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : ChainComplex C ℕ :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).obj (P.X p)

/-- The actual resolution-degree-zero row of a double-complex map. -/
def colZeroMap
    {P Q : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (w : P ⟶ Q) : (P.flip).X 0 ⟶ (Q.flip).X 0 :=
  ((flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)).map w).f 0

end HomologicalComplex₂

namespace CategoryTheory

open HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An upper-half-plane projective Cartan--Eilenberg resolution with full
integer original degrees and the original boundary/homology augmentation data. -/
structure CartanEilenbergResolutionInt (A : ChainComplex C ℤ) where
  /-- The actual commuting bicomplex on the integer grid. -/
  bicomplex : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)
  /-- Resolution degrees below zero vanish. -/
  vanishes : ∀ p q : ℤ, q < 0 → IsZero ((bicomplex.X p).X q)
  /-- Every column over a zero original term is zero. -/
  col_zero : ∀ p : ℤ, IsZero (A.X p) → ∀ q : ℤ, IsZero ((bicomplex.X p).X q)
  /-- Every original bicomplex term is projective. -/
  projective : ∀ p q : ℤ, Projective ((bicomplex.X p).X q)
  /-- The augmentation on the original resolution-degree-zero row. -/
  aug : (bicomplex.flip).X 0 ⟶ A
  /-- The augmentation kills the actual vertical differential into degree zero. -/
  aug_vertical_zero : ∀ p : ℤ, (bicomplex.X p).d 1 0 ≫ aug.f p = 0
  /-- The augmentation on the actual horizontal boundary complex. -/
  boundariesAug : ∀ p : ℤ,
    hBoundaries bicomplex p ⟶ (ChainComplex.single₀ C).obj (A.boundaries p)
  /-- The augmentation on the actual horizontal homology complex. -/
  homologyAug : ∀ p : ℤ,
    hHomologyCx bicomplex p ⟶ (ChainComplex.single₀ C).obj (A.homology p)
  /-- The boundary augmentation in degree zero is induced by `aug`. -/
  boundaries_aug_zero : ∀ p : ℤ, (boundariesAug p).f 0 = boundariesMap aug p
  /-- The homology augmentation in degree zero is induced by `aug`. -/
  homology_aug_zero : ∀ p : ℤ, (homologyAug p).f 0 = homologyMap aug p
  /-- The boundary complex and its stored augmentation are an actual
  projective resolution of the original boundary object. -/
  boundaries_resolution : ∀ p : ℤ,
    ∃ R : ProjectiveResolution (A.boundaries p),
      ∃ h : R.complex = hBoundaries bicomplex p, h ▸ R.π = boundariesAug p
  /-- The homology complex and its stored augmentation are an actual
  projective resolution of the original homology object. -/
  homology_resolution : ∀ p : ℤ,
    ∃ R : ProjectiveResolution (A.homology p),
      ∃ h : R.complex = hHomologyCx bicomplex p, h ▸ R.π = homologyAug p

namespace CartanEilenbergResolutionInt

variable {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- The actual boundary resolution selected from the stored resolution data. -/
def boundaryResolution (p : ℤ) : ProjectiveResolution (A.boundaries p) :=
  Classical.choose (Q.boundaries_resolution p)

theorem boundaryResolution_complex (p : ℤ) :
    (Q.boundaryResolution p).complex = hBoundaries Q.bicomplex p :=
  Classical.choose (Classical.choose_spec (Q.boundaries_resolution p))

theorem boundaryResolution_π (p : ℤ) :
    Q.boundaryResolution_complex p ▸ (Q.boundaryResolution p).π = Q.boundariesAug p :=
  Classical.choose_spec (Classical.choose_spec (Q.boundaries_resolution p))

/-- The actual homology resolution selected from the stored resolution data. -/
def homologyResolution (p : ℤ) : ProjectiveResolution (A.homology p) :=
  Classical.choose (Q.homology_resolution p)

theorem homologyResolution_complex (p : ℤ) :
    (Q.homologyResolution p).complex = hHomologyCx Q.bicomplex p :=
  Classical.choose (Classical.choose_spec (Q.homology_resolution p))

theorem homologyResolution_π (p : ℤ) :
    Q.homologyResolution_complex p ▸ (Q.homologyResolution p).π = Q.homologyAug p :=
  Classical.choose_spec (Classical.choose_spec (Q.homology_resolution p))

/-- The entire vertical map into the augmentation row is annihilated by `aug`. -/
@[reassoc]
theorem verticalMap_aug : (Q.bicomplex.flip).d 1 0 ≫ Q.aug = 0 := by
  ext p
  exact Q.aug_vertical_zero p

/-- The column augmentation is built from the actual degree-zero augmentation. -/
def columnAugmentation (p : ℤ) :
    colCx Q.bicomplex p ⟶ (ChainComplex.single₀ C).obj (A.X p) :=
  (ChainComplex.toSingle₀Equiv (colCx Q.bicomplex p) (A.X p)).symm
    ⟨Q.aug.f p, Q.aug_vertical_zero p⟩

@[simp]
theorem columnAugmentation_f_zero (p : ℤ) :
    (Q.columnAugmentation p).f 0 = Q.aug.f p :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The cycle augmentation is induced by `aug` and the actual cycles functor. -/
def cyclesAugmentation (p : ℤ) :
    hCycles Q.bicomplex p ⟶ (ChainComplex.single₀ C).obj (A.cycles p) :=
  (ChainComplex.toSingle₀Equiv (hCycles Q.bicomplex p) (A.cycles p)).symm
    ⟨cyclesMap Q.aug p, by
      change cyclesMap ((Q.bicomplex.flip).d 1 0) p ≫ cyclesMap Q.aug p = 0
      rw [← cyclesMap_comp, Q.verticalMap_aug, cyclesMap_zero]⟩

@[simp]
theorem cyclesAugmentation_f_zero (p : ℤ) :
    (Q.cyclesAugmentation p).f 0 = cyclesMap Q.aug p :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end CartanEilenbergResolutionInt

end CategoryTheory

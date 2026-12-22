/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import Lean.Elab.Tactic.Omega

/-!
# Augmenting a natural-number chain of integer chain complexes

Let P be a chain complex of integer chain complexes and ε : P.X 0 ⟶ A
an augmentation annihilating P.d 1 0. Augmentation places A
in row zero and P.X m in row m + 1. Extending by zero to integer rows
and exchanging the two indices gives the augmented bicomplex.

The coordinate isomorphisms below identify its zeroth and positive rows.
Negative rows lie outside the extension image and are zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)

/-- The augmented rows have A in row zero and P.X m in row m + 1. -/
abbrev rows : ChainComplex (ChainComplex C ℤ) ℕ := P.augment ε hε

/-- The unaugmented rows extended by zero, with the integer horizontal index first. -/
abbrev originalBicomplex : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  HomologicalComplex₂.flip (P.extend ComplexShape.embeddingDownNatToInt)

/-- The augmented rows extended by zero, with the integer horizontal index first. -/
abbrev augmentedBicomplex :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  HomologicalComplex₂.flip ((rows P A ε hε).extend ComplexShape.embeddingDownNatToInt)

/-- A component at a natural row index has the value from P. -/
def originalPointIso (p : ℤ) (m : ℕ) :
    ((originalBicomplex P).X p).X (m : ℤ) ≅ (P.X m).X p :=
  (HomologicalComplex.eval C (ComplexShape.down ℤ) p).mapIso
    (P.extendXIso ComplexShape.embeddingDownNatToInt (rfl : (m : ℤ) = m))

/-- The zeroth augmented row has component A.X p. -/
def augmentedZeroIso (p : ℤ) :
    ((augmentedBicomplex P A ε hε).X p).X 0 ≅ A.X p :=
  (HomologicalComplex.eval C (ComplexShape.down ℤ) p).mapIso
    ((rows P A ε hε).extendXIso ComplexShape.embeddingDownNatToInt
      (rfl : (0 : ℤ) = 0))

/-- A positive augmented component has the preceding unaugmented row value. -/
def augmentedSuccIso (p : ℤ) (m : ℕ) :
    ((augmentedBicomplex P A ε hε).X p).X ((m + 1 : ℕ) : ℤ) ≅ (P.X m).X p :=
  (HomologicalComplex.eval C (ComplexShape.down ℤ) p).mapIso
    ((rows P A ε hε).extendXIso ComplexShape.embeddingDownNatToInt
      (rfl : ((m + 1 : ℕ) : ℤ) = m + 1))

/-- A positive augmented component is the preceding unaugmented extended component. -/
def augmentedOriginalIso (p : ℤ) (m : ℕ) :
    ((augmentedBicomplex P A ε hε).X p).X ((m + 1 : ℕ) : ℤ) ≅
      ((originalBicomplex P).X p).X (m : ℤ) :=
  augmentedSuccIso P A ε hε p m ≪≫ (originalPointIso P p m).symm

private theorem extendedPoint_negative
    (T : ChainComplex (ChainComplex C ℤ) ℕ) (p q : ℤ) (hq : q < 0) :
    IsZero (((HomologicalComplex₂.flip
      (T.extend ComplexShape.embeddingDownNatToInt)).X p).X q) := by
  have hT : IsZero ((T.extend ComplexShape.embeddingDownNatToInt).X q) :=
    T.isZero_extend_X ComplexShape.embeddingDownNatToInt q (by
      intro m
      change (m : ℤ) ≠ q
      omega)
  apply (IsZero.iff_id_eq_zero _).mpr
  have h : 𝟙 ((T.extend ComplexShape.embeddingDownNatToInt).X q) = 0 :=
    hT.eq_of_src _ _
  exact congrArg (fun f => f.f p) h

/-- Negative unaugmented rows are zero because they are outside the extension image. -/
theorem originalPoint_negative (p q : ℤ) (hq : q < 0) :
    IsZero (((originalBicomplex P).X p).X q) :=
  extendedPoint_negative P p q hq

/-- Negative augmented rows are zero because they are outside the extension image. -/
theorem augmentedPoint_negative (p q : ℤ) (hq : q < 0) :
    IsZero (((augmentedBicomplex P A ε hε).X p).X q) :=
  extendedPoint_negative (rows P A ε hε) p q hq

end HomologicalComplex₂.NatRowAugmentation

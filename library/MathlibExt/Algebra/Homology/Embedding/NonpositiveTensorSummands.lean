/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import MathlibExt.CategoryTheory.DGSource.CochainTensorDifferential
public import MathlibExt.Algebra.Homology.TensorDifferentialDownNat

/-!
# Tensor summands after extension to nonpositive degrees

Let `K` and `L` be nonnegative chain complexes of modules over a commutative ring. Reversing
the grading extends them to integer cochain complexes. A homogeneous tensor in the two
extensions maps to the same tensor in the extended total complex; a summand with a positive
input degree is zero.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits HomologicalComplex

namespace HomologicalComplex.NonpositiveTensor

universe u
variable {k : Type u} [CommRing k] (K L : ChainComplex (ModuleCat.{u} k) ℕ)

/-- Extension by zero from homological to nonpositive cohomological degrees. -/
abbrev nonpos (K : ChainComplex (ModuleCat.{u} k) ℕ) := K.extend (ComplexShape.embeddingUpIntLE 0)

/-- Identify a term of the extension with the original chain term. -/
abbrev nonposIso {p : ℕ} {i : ℤ} (hi : -(p : ℤ) = i) : (nonpos K).X i ≅ K.X p :=
  K.extendXIso _ (by simpa using hi)

/-- Inclusion of a pair of extended terms in the extension of the tensor product. -/
def tensorPiece (i j n : ℤ) (h : i + j = n) :
    (nonpos K).X i ⊗ (nonpos L).X j ⟶ (nonpos (HomologicalComplex.tensorObj K L)).X n :=
  if h₀ : i ≤ 0 ∧ j ≤ 0 then
    ((nonposIso K (p := (-i).toNat) (by omega)).hom ⊗ₘ
      (nonposIso L (p := (-j).toNat) (by omega)).hom) ≫
    ιTensorObj K L (-i).toNat (-j).toNat _ rfl ≫
      (nonposIso (HomologicalComplex.tensorObj K L) (p := (-i).toNat + (-j).toNat) (by omega)).inv
  else 0

/-- The summand inclusion with freely specified homological degree names. -/
lemma tensorPiece_eq {i j n : ℤ} (h : i + j = n) {p q t : ℕ} (hp : -(p : ℤ) = i)
    (hq : -(q : ℤ) = j) (ht : p + q = t) :
    tensorPiece K L i j n h = ((nonposIso K hp).hom ⊗ₘ (nonposIso L hq).hom) ≫
      ιTensorObj K L p q t ht ≫
        (nonposIso (HomologicalComplex.tensorObj K L) (p := t) (by omega)).inv := by
  obtain rfl : p = (-i).toNat := by omega
  obtain rfl : q = (-j).toNat := by omega
  subst t
  rw [tensorPiece, dite_eq_left (show i ≤ 0 ∧ j ≤ 0 by omega)]

/-- Assemble the tensor summands into a map of modules in each total degree. -/
def tensorComponent (n : ℤ) :
    (nonpos K ⊗ nonpos L).X n ⟶ (nonpos (HomologicalComplex.tensorObj K L)).X n :=
  mapBifunctorDesc (tensorPiece K L · · n ·)

end HomologicalComplex.NonpositiveTensor

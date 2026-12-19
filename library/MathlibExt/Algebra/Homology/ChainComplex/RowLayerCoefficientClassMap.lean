/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerTotal
public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientKernelComparison

/-!
# Coefficient cycles and the homology of a row layer

Apply coefficients to the original row, take the native cycle comparison, and
then use the canonical cycle map of its row layer. The resulting class map lands
in the homology of the layer total of the mapped row. It does not land in the
image under the functor of the original layer homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)

/-- Mapping the entries and differentials of a double complex applies the functor twice.

The object \(FQ\) has row \(k\) equal to the native mapped complex \(F(Q_k)\). -/
abbrev coefficientRowObject : ChainComplex (ChainComplex D ℤ) ℕ :=
  ((F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj Q

variable [(rowLayerBicomplex (coefficientRowObject F Q) k).HasTotal
  (ComplexShape.down ℤ)]

/-- The coefficient class map sends the image of original row cycles to mapped-layer homology.

It is \(FZ_p(Q_k)\xrightarrow{\kappa_p}Z_p(FQ_k)
\xrightarrow{c}Z_{p+k}(\operatorname{Tot}L_k(FQ))\xrightarrow{\pi}H_{p+k}\).
The target is the homology of the mapped row layer, not \(F(H_{p+k})\). -/
noncomputable def rowLayerCoefficientClassMap (p : ℤ) :
    F.obj ((Q.X k).cycles p) ⟶
      ((rowLayerBicomplex (coefficientRowObject F Q) k).total
        (ComplexShape.down ℤ)).homology (p + k) :=
  HomologicalComplex.cycleCoefficientComparison F (Q.X k) p ≫
    rowLayerCycleMap (coefficientRowObject F Q) k p ≫
      ((rowLayerBicomplex (coefficientRowObject F Q) k).total
        (ComplexShape.down ℤ)).homologyπ (p + k)

/-- The coefficient class map is epi when the functor preserves the outgoing row kernel.

The cycle comparison is then invertible, and the remaining composite is the
canonical epimorphism from row cycles proved for the row-layer construction.
No homology isomorphism or global exactness premise is assumed. -/
theorem rowLayerCoefficientClassMap_epi (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p (p - 1)) 0) F] :
    Epi (rowLayerCoefficientClassMap F Q k p) := by
  haveI : PreservesLimit (parallelPair ((Q.X k).d p
      ((ComplexShape.down ℤ).next p)) 0) F := by
    simpa using (inferInstance :
      PreservesLimit (parallelPair ((Q.X k).d p (p - 1)) 0) F)
  haveI := rowLayerCycleMap_homologyπ_epi (coefficientRowObject F Q) k p
  dsimp only [rowLayerCoefficientClassMap]
  infer_instance

end ChainComplex

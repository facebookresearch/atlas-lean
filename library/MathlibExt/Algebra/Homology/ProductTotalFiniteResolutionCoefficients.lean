/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalFiniteResolutionSupport
public import MathlibExt.Algebra.Homology.BoundedTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.TotalCoefficientNaturality

/-!
# Additive coefficients on unbounded-input finite-resolution totals

Finite resolution-axis support is retained by arbitrary additive coefficient
functors. It earns preservation of every original diagonal coproduct and hence
the actual original total comparison. The original input coordinate is unbounded;
neither exactness nor countable-product preservation of the coefficient functor
is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (N : ℕ) (htop : ∀ p q : ℤ, (N : ℤ) ≤ q → IsZero ((M.X p).X q))

/-- **Coefficient functors retain the upper resolution support.** Additivity
preserves the actual zero cell at every resolution index $q\ge N$, while the
input index remains arbitrary.

Source: derived here. -/
include htop in
lemma mappedOriginalBicomplex_finite_resolution_width (p q : ℤ) (hq : (N : ℤ) ≤ q) :
    IsZero (((mappedOriginalBicomplex F M).X p).X q) := F.op.map_isZero (htop p q hq)

/-- **The mapped original total exists.** Both resolution support conditions
are preserved by $F^{\mathrm{op}}$, and therefore earn the mapped original total
without an input lower bound or a supplied total witness.

Source: derived here. -/
def mappedProductTotalHasTotal_of_finite_resolution_width :
    (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
  productTotalHasTotal_of_finite_resolution_width (mappedOriginalBicomplex F M)
    (mappedOriginalBicomplex_negative F M hneg) N
    (mappedOriginalBicomplex_finite_resolution_width F M N htop)

/-- **Every original diagonal coproduct is preserved.** The same finite set of
original resolution indices supports each total degree, so additivity preserves
that original coproduct diagram. This is earned from the actual cells.

Source: derived here. -/
def finiteResolutionDiagonalCoefficientPreserves (n : ℤ) :
    PreservesColimit (Discrete.functor
      (fun pq : originalIntegerDiagonal n => (M.X pq.val.1).X pq.val.2)) F.op :=
  preservesCoproductOfFiniteSupport F.op
    (fun pq : originalIntegerDiagonal n => (M.X pq.val.1).X pq.val.2)
    N (boundedOriginalDiagonalEmbedding n N) (boundedOriginalDiagonalEmbedding_injective n N)
    (finiteResolutionDiagonal_isZero_outside M hneg N htop n)

/-- **The actual opposite total coefficient comparison.** Both original totals
are earned from the same finite resolution width, and the existing original
finite-diagonal comparison is an isomorphism for arbitrary additive $F$.

Source: derived here. -/
def finiteResolutionTotalCoefficientIso :
    letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hneg N htop
    letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
      mappedProductTotalHasTotal_of_finite_resolution_width F M hneg N htop
    (mappedOriginalBicomplex F M).total (.down ℤ) ≅
      (F.op.mapHomologicalComplex (.down ℤ)).obj (M.total (.down ℤ)) := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hneg N htop
  letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
    mappedProductTotalHasTotal_of_finite_resolution_width F M hneg N htop
  exact totalCoefficientIso F.op (.down ℤ) M
    (finiteResolutionDiagonalCoefficientPreserves F M hneg N htop)

/-- **The same original product total after additive coefficients.** Native
unop gives the actual complex isomorphism
$F(\operatorname{Tot}(M)^{\mathrm{unop}})\cong
\operatorname{Tot}(F^{\mathrm{op}}M)^{\mathrm{unop}}$, retaining unbounded input.

Source: derived here. -/
def finiteResolutionProductTotalCoefficientIso :
    letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hneg N htop
    letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
      mappedProductTotalHasTotal_of_finite_resolution_width F M hneg N htop
    (F.mapHomologicalComplex (.up ℤ)).obj ((M.total (.down ℤ)).unop) ≅
      ((mappedOriginalBicomplex F M).total (.down ℤ)).unop := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hneg N htop
  letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
    mappedProductTotalHasTotal_of_finite_resolution_width F M hneg N htop
  exact (unopFunctor D (.down ℤ)).mapIso (finiteResolutionTotalCoefficientIso F M hneg N htop).op

end HomologicalComplex₂

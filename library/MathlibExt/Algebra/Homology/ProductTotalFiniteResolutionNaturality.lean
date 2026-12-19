/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalFiniteResolutionCoefficients

/-!
# Coefficient naturality for the original finite-resolution total

The input coordinate of $M$ remains integer-unbounded. Its original resolution
support $0\le q<N$ earns all three totals and the coefficient comparisons for
arbitrary additive $F,G:C\to D$. A natural transformation $\eta:F\to G$ acts
through the same original cells, total injections and diagonal comparison.
No exactness or output comparison is a hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (N : ℕ) (htop : ∀ p q : ℤ, (N : ℤ) ≤ q → IsZero ((M.X p).X q))

local notation "MF" => mappedOriginalBicomplex F M
local notation "MG" => mappedOriginalBicomplex G M

/-- **The actual opposite coefficient map.** Map $\eta^{\mathrm{op}}$ through
the two original complex structures. Its direction is $G^{\mathrm{op}}M\to
F^{\mathrm{op}}M$, as required before applying the native unop functor.

Source: derived here. -/
def finiteResolutionOppositeCoefficient (η : F ⟶ G) : MG ⟶ MF :=
  mapCoefficientBicomplexNatTrans G.op F.op η.op M

/-- **The actual original mapped product-total coefficient.** Totalize the
opposite coefficient and apply native unop. The result acts between the two
same original product totals, whose existence is earned from the finite support.

Source: derived here. -/
def finiteResolutionProductTotalCoefficient (η : F ⟶ G) :
    letI : MF.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
      F M hneg N htop
    letI : MG.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
      G M hneg N htop
    (MF.total (.down ℤ)).unop ⟶ (MG.total (.down ℤ)).unop := by
  letI : MF.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
    F M hneg N htop
  letI : MG.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
    G M hneg N htop
  exact (unopFunctor D (.down ℤ)).map
    (total.map (finiteResolutionOppositeCoefficient F G M η) (.down ℤ)).op

/-- **Actual coefficient components before totalization.** At each original
cell $(p,q)$, the opposite coefficient is exactly $(\eta_{M^{p,q}})^{\mathrm{op}}$.
The support and original integer coordinates are unchanged.

Source: derived here. -/
lemma finiteResolutionOppositeCoefficient_f (η : F ⟶ G) (p q : ℤ) :
    ((finiteResolutionOppositeCoefficient F G M η).f p).f q =
      (η.app (unop ((M.X p).X q))).op := rfl

/-- **Naturality of the actual opposite total comparison.** The original total
map of $\eta^{\mathrm{op}}$ commutes with both earned coefficient comparisons and
the native coefficient on the original total. This is the generic original
injection square, applied under the earned finite-resolution support.

Source: derived here. -/
lemma finiteResolutionTotalCoefficientIso_naturality (η : F ⟶ G) :
    letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hneg N htop
    letI : MF.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
      F M hneg N htop
    letI : MG.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
      G M hneg N htop
    total.map (finiteResolutionOppositeCoefficient F G M η) (.down ℤ) ≫
        (finiteResolutionTotalCoefficientIso F M hneg N htop).hom =
      (finiteResolutionTotalCoefficientIso G M hneg N htop).hom ≫
        (η.op.mapHomologicalComplex (.down ℤ)).app (M.total (.down ℤ)) := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hneg N htop
  letI : MF.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
    F M hneg N htop
  letI : MG.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
    G M hneg N htop
  exact totalCoefficientComparison_natTrans G.op F.op (.down ℤ) η.op M

/-- **Naturality after native unop.** The original product-total coefficient
commutes with $F(\operatorname{Tot}(M)^{\mathrm{unop}})\cong
\operatorname{Tot}(F^{\mathrm{op}}M)^{\mathrm{unop}}$ and its $G$ counterpart.
Only the finite resolution support and additivity are used.

Source: derived here. -/
lemma finiteResolutionProductTotalCoefficientIso_naturality (η : F ⟶ G) :
    letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hneg N htop
    letI : MF.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
      F M hneg N htop
    letI : MG.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
      G M hneg N htop
    (finiteResolutionProductTotalCoefficientIso F M hneg N htop).hom ≫
        finiteResolutionProductTotalCoefficient F G M hneg N htop η =
      (η.mapHomologicalComplex (.up ℤ)).app ((M.total (.down ℤ)).unop) ≫
        (finiteResolutionProductTotalCoefficientIso G M hneg N htop).hom := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hneg N htop
  letI : MF.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
    F M hneg N htop
  letI : MG.HasTotal (.down ℤ) := mappedProductTotalHasTotal_of_finite_resolution_width
    G M hneg N htop
  have h := finiteResolutionTotalCoefficientIso_naturality F G M hneg N htop η
  have h' := congrArg (fun f => (unopFunctor D (.down ℤ)).map f.op) h
  simp only [op_comp, Functor.map_comp] at h'
  exact h'

end HomologicalComplex₂

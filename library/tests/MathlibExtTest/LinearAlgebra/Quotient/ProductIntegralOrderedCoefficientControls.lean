/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.LinearAlgebra.Quotient.ProductIntegralRelationKernelControls

/-!
# Actual original integral product coefficient actions retain noncommutative order

The product relation pair E has upper/lower actions; F has lower/upper
actions. Their original ordered coefficient quotient products differ on
the actual diagonal first-generator class. The first original component
is the published nonzero twice-first-generator class in one order and zero
in the other, retained by the native quotient product chart.

No commutative End-ring or prescribed product action is assumed; the base
ring remains the original commutative integer ring.

Source: derived here.
-/

@[expose] public noncomputable section

open MathlibExt.FiniteRelationCoefficient MathlibExt.ProductRelationCoefficient

namespace MathlibExtTest.ProductIntegralOrderedCoefficientControls

open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls
open ProductIntegralRelationKernelControls

/-- **The original reversed product End pair is explicit.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators
and C=V/range A. Put x=upperPair, y=lowerPair, E=productRelationPair x y, F=productRelationPair y x,
C_2=(V×V)/range(A.prodMap A), q_Δ=[(g_0,g_0)] and c=productQuotientChart A A. Multiplication is the
original ordered End composition.

The actual pair is \(F=y\times x\), with lower first and upper second component action.

Source: derived here.
-/
def F := productRelationPair lowerPair upperPair

/-- **The original diagonal first-generator product coefficient class is explicit.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators
and C=V/range A. Put x=upperPair, y=lowerPair, E=productRelationPair x y, F=productRelationPair y x,
C_2=(V×V)/range(A.prodMap A), q_Δ=[(g_0,g_0)] and c=productQuotientChart A A. Multiplication is the
original ordered End composition.

The actual class is \(q_\Delta=[(g_0,g_0)]\in C_2\).

Source: derived here.
-/
def qΔ : C₂ := Submodule.Quotient.mk (gen0,gen0)

/-- **The first original ordered product has the retained component pair.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators
and C=V/range A. Put x=upperPair, y=lowerPair, E=productRelationPair x y, F=productRelationPair y x,
C_2=(V×V)/range(A.prodMap A), q_Δ=[(g_0,g_0)] and c=productQuotientChart A A. Multiplication is the
original ordered End composition.

One has \(EF=(xy)\times(yx)\) in the actual relation-pair ring.

**Context.** Native product relation-pair multiplication retains the original coefficient/relation
composition order in both components.

Source: derived here.
-/
theorem E_mul_F : E * F = productRelationPair (upperPair * lowerPair) (lowerPair * upperPair) :=
  ((productRelationPairRingHom A A).map_mul (upperPair,lowerPair) (lowerPair,upperPair)).symm

/-- **The reversed original ordered product has the reversed retained component pair.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators
and C=V/range A. Put x=upperPair, y=lowerPair, E=productRelationPair x y, F=productRelationPair y x,
C_2=(V×V)/range(A.prodMap A), q_Δ=[(g_0,g_0)] and c=productQuotientChart A A. Multiplication is the
original ordered End composition.

One has \(FE=(yx)\times(xy)\).

Source: derived here.
-/
theorem F_mul_E : F * E = productRelationPair (lowerPair * upperPair) (upperPair * lowerPair) :=
  ((productRelationPairRingHom A A).map_mul (lowerPair,upperPair) (upperPair,lowerPair)).symm

/-- **The actual first-component value of the original product EF is nonzero.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators
and C=V/range A. Put x=upperPair, y=lowerPair, E=productRelationPair x y, F=productRelationPair y x,
C_2=(V×V)/range(A.prodMap A), q_Δ=[(g_0,g_0)] and c=productQuotientChart A A. Multiplication is the
original ordered End composition.

One has \(c(\bar b_{EF}(q_\Delta))_0=[2g_0]\ne0\).

**Context.** Native original product chart action retains the published actual upper/lower quotient
coefficient value on the original class \([g_0]\).

Source: derived here.
-/
theorem E_F_first_value : (productQuotientChart A A (relationQuotientEnd (E * F) qΔ)).1 =
    (Submodule.Quotient.mk ((2 : ℤ) • gen0) : C) := by
  rw [E_mul_F,productQuotientChart_action_value]
  exact upper_lower_quotient_gen0

/-- **The actual first-component value of the reversed original product FE is zero.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators
and C=V/range A. Put x=upperPair, y=lowerPair, E=productRelationPair x y, F=productRelationPair y x,
C_2=(V×V)/range(A.prodMap A), q_Δ=[(g_0,g_0)] and c=productQuotientChart A A. Multiplication is the
original ordered End composition.

One has \(c(\bar b_{FE}(q_\Delta))_0=0\).

**Context.** The actual original reversed coefficient action retains the published lower/upper zero
value on the original first-generator class.

Source: derived here.
-/
theorem F_E_first_value :
    (productQuotientChart A A (relationQuotientEnd (F * E) qΔ)).1 = (0 : C) := by
  rw [F_mul_E,productQuotientChart_action_value]
  exact lower_upper_quotient_gen0

/-- **The actual original product quotient coefficient Ends are unequal.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators
and C=V/range A. Put x=upperPair, y=lowerPair, E=productRelationPair x y, F=productRelationPair y x,
C_2=(V×V)/range(A.prodMap A), q_Δ=[(g_0,g_0)] and c=productQuotientChart A A. Multiplication is the
original ordered End composition.

One has \(\bar b_{EF}\ne\bar b_{FE}\) on \(C_2\).

**Context.** Their first-component values at the actual diagonal class are the proved nonzero
original \([2g_0]\) and zero, respectively.

Source: derived here.
-/
theorem original_ordered_product_actions_unequal :
    relationQuotientEnd (E * F) ≠ relationQuotientEnd (F * E) := by
  intro h
  have hv := congrArg (fun q : C₂ => (productQuotientChart A A q).1) (LinearMap.congr_fun h qΔ)
  rw [E_F_first_value,F_E_first_value] at hv
  exact twice_gen0_class_nonzero hv

end MathlibExtTest.ProductIntegralOrderedCoefficientControls

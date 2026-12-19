/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalSquareZeroIdealHigherCup
public import MathlibExtTest.RingTheory.OriginalIntegerIdealNativeH1NonflatControls

/-!
# Actual original split-ideal multiplication contracts nonzero native H1 inputs

Retain the published original split ring, its nonzero square-zero ideal and
integer crossed coefficient. The actual original ideal multiplication morphism
has zero contracted cup image while the original native H1 class is nonzero and
the original integral coefficient remains nonflat.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ActualSplitIdealHigherCup

open CategoryTheory
open MathlibExt.OriginalHigherCupCoefficients
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExtTest.NonflatSplitRouteCoefficients
open MathlibExtTest.IntegerCrossedGaugeControl
open MathlibExtTest.IntegerIdealNativeH1Control
open scoped TensorProduct

local notation "T" => TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- **The actual original split-ideal multiplication has zero higher cup morphism.**
Fix the original \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), ideal \(I=\ker p\),
integer group \(G\), and original trivial unit map \(v\). In all original
degrees \(p,q\), the computed original product gives
\[\smile_{\mu_I}=0.\]
The ideal and its original epsilon are retained; no arbitrary product morphism
or zero-cup hypothesis is supplied.

Source: derived here.
-/
theorem actualSplitIdealHigherCup_zero (p q : ℕ) :
    originalIdealContractedHigherCup PUnit.{1} squareZeroIdeal integerUnitBase p q = 0 :=
  originalIdealContractedHigherCup_zero_of_squareZero PUnit.{1} squareZeroIdeal
    integerUnitBase squareZeroIdeal_products p q

/-- **The actual zero ideal-product cup retains a nonzero original native H1 input.**
For the same original split ideal, use the published native class
\(x=F_v(n\mapsto n\varepsilon)\). Then
\[x\ne0,\qquad\smile_{\mu_I}:H^1(G,A_I)\otimes H^1(G,A_I)\to H^2(G,A_\top)
  \text{ is zero}.\]
The nonzero input is the original ideal class; only its actual coefficient-product
contraction is claimed zero.

Source: derived here.
-/
theorem actualSplitIdealHigherCup_nonzero_input_zero_product :
    originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon ≠ 0 ∧
      originalIdealContractedHigherCup PUnit.{1} squareZeroIdeal integerUnitBase 1 1 = 0 :=
  ⟨originalIntegerCrossedNativeH1_nonzero, actualSplitIdealHigherCup_zero 1 1⟩

/-- **Actual original higher cup zero products retain the nonflat integer coefficient.**
For the original \(T,I,\varepsilon,G,v,x\) above,
\[x\ne0,\quad\smile_{\mu_I}=0,\quad2:\mathbb Z\to\mathbb Z\text{ injective},
  \quad2\otimes1_T\text{ not injective}.\]
All four statements concern the original published ideal and epsilon coefficient;
no tensor exactness or expected higher-cup conclusion is assumed.

Source: derived here.
-/
theorem actualSplitIdealHigherCup_nonzero_nonflat_control :
    originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon ≠ 0 ∧
      originalIdealContractedHigherCup PUnit.{1} squareZeroIdeal integerUnitBase 1 1 = 0 ∧
      Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) :=
  ⟨originalIntegerCrossedNativeH1_nonzero, actualSplitIdealHigherCup_zero 1 1,
    integerTwo_original_injective, integerTwo_tensor_not_injective⟩

end MathlibExtTest.ActualSplitIdealHigherCup

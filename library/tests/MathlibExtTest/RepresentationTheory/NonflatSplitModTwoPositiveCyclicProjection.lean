/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.RepresentationTheory.NonflatSplitModTwoAllPositiveCyclicClasses
public import MathlibExtTest.RingTheory.OriginalSplitProjectionNativeH1Reduction
public import MathlibExt.RingTheory.OriginalIdealNativeCohomologyCoefficientDegrees

/-!
# Actual split projection kills the original positive cyclic classes

Keep the actual square-zero projection and ideal coefficient map. The original
ideal map is zero, so the existing native coefficient cohomology map is zero in
every degree. It therefore kills the original nonzero finite-cyclic classes,
while their original integral tensor coefficient remains nonflat.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatPositiveCyclicProjection

open CategoryTheory
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExtTest.NonflatSplitRouteCoefficients
open MathlibExtTest.SplitProjectionNativeH1Control
open MathlibExtTest.NonflatPositiveCyclicClasses

local notation "T" => TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- **The actual original split projection gives zero coefficient maps in every degree.**
Fix the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), projection
\(p:T\to\mathbb Z/2\), actual ideal \(I=\ker p\), original finite group
\(G=\operatorname{Multiplicative}(\mathbb Z/2)\), and original trivial unit map
\(v:G\to T^\times\). The original ideal map \(p_I:I\to0\) is zero, hence
\[H^n(p_I)=0\qquad(n\in\mathbb N).\]
This is the existing native coefficient map of the original ring and ideal maps.

Source: derived here.
-/
theorem originalModTwoSplitProjection_cohomology_zero (n : ℕ) :
    idealCoefficientNativeCohomologyMapAtHeight PUnit.{1} squareZeroIdeal
      (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero
      originalModTwoCyclicUnitBase n = 0 :=
  idealCoefficientNativeCohomologyMapAtHeight_eq_zero PUnit.{1} squareZeroIdeal
    (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero
    originalModTwoCyclicUnitBase n originalProjectionIdealCoefficient_zero

/-- **The actual original projection kills each nonzero positive cyclic class.**
With \(T,p,I,G,v\) above and the original nonzero class
\(c_n=E_n^{-1}(\operatorname{up}(\varepsilon))\) for \(n>0\), the actual
coefficient map satisfies
\[H^n(p_I)(c_n)=0.\]
The original scalar, unit action, ideal and coefficient epsilon are retained.

Source: derived here.
-/
theorem originalModTwoSplitProjection_kills_positive_class (n : ℕ) (hn : 0 < n) :
    idealCoefficientNativeCohomologyMapAtHeight PUnit.{1} squareZeroIdeal
      (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero
      originalModTwoCyclicUnitBase n (originalModTwoPositiveCyclicClass n hn) = 0 := by
  rw [originalModTwoSplitProjection_cohomology_zero] <;> rfl

/-- **The actual original projection fails to be injective in every positive degree.**
For the same original \(T,p,I,G,v\) and each \(n>0\),
\[H^n(p_I)\text{ is not injective}.\]
The original nonzero coefficient class \(c_n\) is killed by that actual map;
no desired kernel or nonmonicity outcome is supplied as a premise.

Source: derived here.
-/
theorem originalModTwoSplitProjection_not_injective_positive (n : ℕ) (hn : 0 < n) :
    ¬ Function.Injective (idealCoefficientNativeCohomologyMapAtHeight PUnit.{1}
      squareZeroIdeal (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero
      originalModTwoCyclicUnitBase n) := by
  intro hi
  apply originalModTwoPositiveCyclicClass_nonzero n hn
  apply hi
  rw [originalModTwoSplitProjection_kills_positive_class, map_zero]

/-- **Original positive cyclic noninjectivity retains the actual nonflat integer coefficient.**
For the original split ring, finite group and \(n>0\),
\[H^n(p_I)\text{ is not injective},\qquad c_n\ne0,\qquad
  2:\mathbb Z\to\mathbb Z\text{ is injective},\qquad
  2\otimes1_T\text{ is not injective}.\]
All four claims use the original projection, original nonzero epsilon and its
published original tensor obstruction.

Source: derived here.
-/
theorem originalModTwoSplitProjection_positive_and_nonflat_control (n : ℕ) (hn : 0 < n) :
    ¬ Function.Injective (idealCoefficientNativeCohomologyMapAtHeight PUnit.{1}
        squareZeroIdeal (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero
        originalModTwoCyclicUnitBase n) ∧
      originalModTwoPositiveCyclicClass n hn ≠ 0 ∧
      Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) :=
  ⟨originalModTwoSplitProjection_not_injective_positive n hn,
    originalModTwoPositiveCyclicClass_nonzero n hn,
    integerTwo_original_injective, integerTwo_tensor_not_injective⟩

end MathlibExtTest.NonflatPositiveCyclicProjection

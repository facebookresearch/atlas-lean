/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalIdealIntegerTensorMultiplication
public import MathlibExt.RepresentationTheory.OriginalHigherCupSquareZeroCoefficientProducts
public import MathlibExtTest.RingTheory.OriginalIntegerIdealNativeH1NonflatControls

/-!
# Original nonzero nonflat ideal coefficients have an actual zero product map

Retain the published native split Mod2 ring, its projection-kernel square-zero
ideal and nonzero epsilon. Its actual integer tensor multiplication kills the
original epsilon pair, while epsilon remains a nonzero native H1 coefficient
and retains the genuine integer-two tensor monicity obstruction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalSquareZeroCupCoefficients

open MathlibExt.OriginalHigherCupCoefficients
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExtTest.NonflatSplitRouteCoefficients
open MathlibExtTest.IntegerCrossedGaugeControl
open MathlibExtTest.IntegerIdealNativeH1Control
open scoped TensorProduct

local notation "T" => TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- **The original nonzero epsilon pair is killed by the actual tensor multiplication.**
Fix the original \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), ideal
\(I=\ker(T\to\mathbb Z/2)\), and nonzero \(\varepsilon=(0,1)\in I\).
The actual original multiplication coefficient satisfies
\[\mu_I(\varepsilon\otimes\varepsilon)=0.\]
The original tensor pair is retained; the claim concerns its actual coefficient
image, without asserting that the tensor pair or a cup class is nonzero.

Source: derived here.
-/
theorem originalEpsilon_tensor_product_image_zero :
    originalIdealIntegerTensorProduct squareZeroIdeal (epsilon ⊗ₜ[ℤ] epsilon) = 0 := by
  rw [originalIdealIntegerTensorProduct_zero_of_squareZero squareZeroIdeal squareZeroIdeal_products]
    <;> rfl

/-- **The actual zero tensor product map retains nonzero original coefficients.**
For \(T,I,\varepsilon,\mu_I\) above,
\[\varepsilon\ne0,\qquad\mu_I=0.\]
The original nonzero ideal is retained, so the zero output coefficient does not
come from replacing the input coefficient by the zero module.

Source: derived here.
-/
theorem originalEpsilon_nonzero_with_zero_product_coefficient :
    epsilon ≠ 0 ∧ originalIdealIntegerTensorProduct squareZeroIdeal = 0 :=
  ⟨epsilon_nonzero,
    originalIdealIntegerTensorProduct_zero_of_squareZero squareZeroIdeal squareZeroIdeal_products⟩

/-- **The original zero product coefficient coexists with a nonzero native H1 class.**
For the same original split ring and ideal, use the original integer group,
trivial unit representation and crossed coefficient \(a(n)=n\varepsilon\).
Its actual native class \(F_v(a)\) satisfies
\[F_v(a)\ne0,\qquad\mu_I=0.\]
Both statements concern the published original coefficient, with no expected
cohomology or product outcome imposed as a premise.

Source: derived here.
-/
theorem originalNonzeroNativeH1_with_zero_product_coefficient :
    originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon ≠ 0 ∧
      originalIdealIntegerTensorProduct squareZeroIdeal = 0 :=
  ⟨originalIntegerCrossedNativeH1_nonzero,
    originalIdealIntegerTensorProduct_zero_of_squareZero squareZeroIdeal squareZeroIdeal_products⟩

/-- **Original nonzero H1 and zero product coefficients retain the nonflat integer control.**
For the original \(T,I,\varepsilon,a,F_v,\mu_I\) above,
\[F_v(a)\ne0,\quad\mu_I=0,\quad 2:\mathbb Z\to\mathbb Z\text{ is injective},
  \quad2\otimes1_T\text{ is not injective}.\]
The original published epsilon tensor witnesses the coefficient monicity loss.
No tensor flatness or false higher-product nonzero claim is used.

Source: derived here.
-/
theorem originalNativeH1_zero_product_and_nonflat_integer_control :
    originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon ≠ 0 ∧
      originalIdealIntegerTensorProduct squareZeroIdeal = 0 ∧
      Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) :=
  ⟨originalIntegerCrossedNativeH1_nonzero,
    originalIdealIntegerTensorProduct_zero_of_squareZero squareZeroIdeal squareZeroIdeal_products,
    integerTwo_original_injective, integerTwo_tensor_not_injective⟩

end MathlibExtTest.OriginalSquareZeroCupCoefficients

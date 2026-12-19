/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealNativeH1CoefficientComposition
public import MathlibExtTest.RingTheory.OriginalIntegerIdealNativeH1NonflatControls

/-!
# Original split projection kills the same nonzero native H1 and nonflat ideal coefficient

The actual projection T=(ZMod2)⋉(ZMod2)→ZMod2 is surjective and kills the original
square-zero ideal. Its earned native H1 coefficient map is zero, although the
original integer crossed class is nonzero. That class retains the original
epsilon coefficient and the published tensor monicity obstruction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.SplitProjectionNativeH1Control

open CategoryTheory
open MathlibExt.UnitGroupLiftReconstruction
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExt.UnitExtensionCoefficients
open MathlibExt.SquareZeroBoundary
open MathlibExtTest.NonflatSplitRouteCoefficients
open MathlibExtTest.IntegerCrossedGaugeControl
open MathlibExtTest.IntegerIdealNativeH1Control
open scoped TensorProduct

local notation "T" => TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- **The actual original split projection maps its square-zero ideal to the zero ideal.**
Use \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), the actual projection
\(p:T\to\mathbb Z/2\), and \(I=\ker p\).
Then
\[I\subseteq p^{-1}(0).\]
The inclusion is the original ideal membership, with no ideal-image outcome premise.

Source: derived here.
-/
def originalProjectionIdealToZero :
    squareZeroIdeal ≤ (⊥ : Ideal (ZMod 2)).comap firstProjection := by
  intro x hx
  change firstProjection x = 0 at hx ⊢
  exact hx

/-- **The actual original ideal coefficient of the split projection is zero.**
Use \(T,p,I\) above and the zero target ideal. For every original \(b\in I\),
\[p_I(b)=0\quad\text{in the actual target ideal}.\]
The statement follows from the original kernel membership of \(b\).

Source: derived here.
-/
theorem originalProjectionIdealCoefficient_zero (b : squareZeroIdeal) :
    idealCoefficientAddMap squareZeroIdeal (⊥ : Ideal (ZMod 2))
      firstProjection originalProjectionIdealToZero b = 0 := by
  apply Subtype.ext
  change firstProjection b.val = 0
  exact b.property

/-- **The original split projection is a genuinely surjective ring coefficient map.**
Use \(T,p\) above. For each original \(r\in\mathbb Z/2\), the original
element \((r,0)\in T\) satisfies \(p(r,0)=r\). Thus
\[p:T\to\mathbb Z/2\quad\text{is surjective}.\]
No surjectivity or faithfulness conclusion is imposed on its native H1 map.

Source: derived here.
-/
theorem originalSplitProjection_surjective : Function.Surjective firstProjection := by
  intro r
  exact ⟨TrivSqZeroExt.inl r, rfl⟩

/-- **The actual original split projection earns the zero native H1 coefficient map.**
Use \(T,p,I\), the original integer group and trivial unit representation \(v\).
Lift the scalar, group and ideal carriers at the explicit zero-height carrier.
Since the actual original map annihilates \(I\),
\[H^1(\Phi_p)=0.\]
This is the existing native cohomology functor applied to an earned zero representation morphism.

Source: derived here.
-/
theorem originalSplitProjection_nativeH1_zero :
    idealCoefficientNativeH1MapAtHeight PUnit.{1} squareZeroIdeal (⊥ : Ideal (ZMod 2))
      firstProjection originalProjectionIdealToZero integerUnitBase = 0 := by
  exact idealCoefficientNativeH1MapAtHeight_eq_zero PUnit.{1} squareZeroIdeal
    (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero integerUnitBase
    originalProjectionIdealCoefficient_zero

/-- **The actual split projection loses a nonzero original native H1 class.**
Use \(T,p,I,v\), \(\varepsilon=(0,1)\), and \(a(n)=n\varepsilon\).
The original native class \(z=F_v(a)\) is nonzero, while
\[H^1(\Phi_p)(z)=0.\]
Therefore the actual native H1 coefficient map is not injective, despite
surjectivity of the original ring coefficient \(p\).

Source: derived here.
-/
theorem originalSplitProjection_nativeH1_not_injective :
    ¬ Function.Injective
      (idealCoefficientNativeH1MapAtHeight PUnit.{1} squareZeroIdeal (⊥ : Ideal (ZMod 2))
        firstProjection originalProjectionIdealToZero integerUnitBase) := by
  intro hinj
  have hz :
      idealCoefficientNativeH1MapAtHeight PUnit.{1} squareZeroIdeal (⊥ : Ideal (ZMod 2))
          firstProjection originalProjectionIdealToZero integerUnitBase
          (originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon) =
        idealCoefficientNativeH1MapAtHeight PUnit.{1} squareZeroIdeal (⊥ : Ideal (ZMod 2))
          firstProjection originalProjectionIdealToZero integerUnitBase 0 := by
    rw [originalSplitProjection_nativeH1_zero] <;> rfl
  exact originalIntegerCrossedNativeH1_nonzero (hinj hz)

/-- **The killed native H1 witness retains the actual original nonflat tensor coefficient.**
Use \(T,p,I,v,a,m\) above and the original integer generator \(g=\mathrm{ofAdd}(1)\).
Let \(c=a_{m,v}(g)=\varepsilon\). Then the native class \(F_v(a)\ne0\) is killed by
the actual projection coefficient map, while \(c\otimes1\ne0\) is killed by
\(1_T\otimes[2]\) and the original integer map \([2]\) remains injective.
Both failures are tied to the same original ideal coefficient.

Source: derived here.
-/
theorem originalSplitProjection_nativeH1_and_nonflat_coefficient :
    let c := actualUnitLiftIdealCoefficient squareZeroIdeal squareZeroIdeal_products
      integerEpsilonUnitLift integerUnitBase (actualCrossedCoefficientUnitLift_reduction
        squareZeroIdeal squareZeroIdeal_products integerUnitBase integerCrossedEpsilon.val
        integerCrossedEpsilon.property.1 integerCrossedEpsilon.property.2)
      (Multiplicative.ofAdd (1 : ℤ))
    originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon ≠ 0 ∧
      idealCoefficientNativeH1MapAtHeight PUnit.{1} squareZeroIdeal (⊥ : Ideal (ZMod 2))
        firstProjection originalProjectionIdealToZero integerUnitBase
        (originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon) = 0 ∧
      c.val ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 ∧
      (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) (c.val ⊗ₜ[ℤ] (1 : ℤ)) = 0 ∧
      Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  refine ⟨originalIntegerCrossedNativeH1_nonzero, ?_,
    (originalIntegerNativeH1_and_nonflat_coefficient).2⟩
  rw [originalSplitProjection_nativeH1_zero] <;> rfl

end MathlibExtTest.SplitProjectionNativeH1Control

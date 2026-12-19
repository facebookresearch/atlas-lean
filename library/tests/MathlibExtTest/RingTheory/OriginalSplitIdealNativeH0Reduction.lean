/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealNativeCohomologyCoefficientDegrees
public import MathlibExtTest.RingTheory.OriginalSplitProjectionNativeH1Reduction

/-!
# The actual split projection kills an original nonzero native H0 fixed coefficient

The original epsilon coefficient of T=(ZMod2)⋉(ZMod2) is fixed by the trivial
integer-group action. The existing native H0 invariant isomorphism gives its
actual nonzero H0 class. The original split projection annihilates the ideal,
so its actual degree-zero coefficient map kills that class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.SplitIdealNativeH0Control

open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExt.SquareZeroBoundary
open MathlibExtTest.NonflatSplitRouteCoefficients
open MathlibExtTest.IntegerCrossedGaugeControl
open MathlibExtTest.SplitProjectionNativeH1Control

local notation "T" => TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- **The original epsilon is an actual native invariant of the ideal representation.**
Use \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual projection-kernel ideal \(I\),
\(\varepsilon=(0,1)\ne0\), and \(G=\mathrm{Multiplicative}(\mathbb Z)\) with trivial \(v\).
The lifted original coefficient \(\mathrm{up}(\varepsilon)\) is fixed by the actual native action.
No invariant-outcome assumption is supplied.

Source: derived here.
-/
def originalEpsilonNativeInvariant :
    (normalizedIdealConjugationIntRep squareZeroIdeal integerUnitBase).ρ.invariants :=
  ⟨ULift.up epsilon, by
    intro g
    apply ULift.ext
    change unitIdealConjugation squareZeroIdeal (1 : Tˣ) epsilon = epsilon
    rw [unitIdealConjugation_one]⟩

/-- **The original fixed epsilon gives an actual native H0 class.**
Use \(T,I,\varepsilon,G,v\) above. The existing native invariant isomorphism defines
\[x_\varepsilon=H0Iso^{-1}(\mathrm{up}(\varepsilon)).\]
This is an element of the existing normalized native H0, with no new H0 factory.

Source: derived here.
-/
def originalEpsilonNativeH0 :
    groupCohomology.H0 (normalizedIdealConjugationIntRep squareZeroIdeal integerUnitBase) :=
  (groupCohomology.H0Iso
    (normalizedIdealConjugationIntRep squareZeroIdeal integerUnitBase)).inv
    originalEpsilonNativeInvariant

/-- **The actual native H0 class retains the original epsilon coefficient.**
Use \(T,I,\varepsilon,G,v,x_\varepsilon\) above. Then
\[\mathrm{down}(H0Iso(x_\varepsilon))=\varepsilon.\]
The equality is the actual inverse law of the existing native invariant isomorphism.

Source: derived here.
-/
theorem originalEpsilonNativeH0_down :
    (((groupCohomology.H0Iso
      (normalizedIdealConjugationIntRep squareZeroIdeal integerUnitBase)).hom
      originalEpsilonNativeH0).val).down = epsilon := by
  have h := (groupCohomology.H0Iso
    (normalizedIdealConjugationIntRep squareZeroIdeal integerUnitBase)).toLinearEquiv.
    apply_symm_apply originalEpsilonNativeInvariant
  exact congrArg (fun b => b.val.down) h

/-- **The actual native H0 fixed class is genuinely nonzero.**
Use \(T,I,\varepsilon,G,v,x_\varepsilon\) above. The original epsilon readout gives
\[x_\varepsilon\ne0.\]
No native H0 nonzero conclusion is used as an input.

Source: derived here.
-/
theorem originalEpsilonNativeH0_nonzero : originalEpsilonNativeH0 ≠ 0 := by
  intro h
  have hd := originalEpsilonNativeH0_down
  rw [h, map_zero] at hd
  exact epsilon_nonzero hd.symm

/-- **The original split projection earns the zero actual native H0 coefficient map.**
Use \(T,p,I,\varepsilon,G,v\) above, with the original zero target ideal.
The actual ideal coefficient map is zero, so the existing native cohomology functor gives
\[H^0(\Phi_p)=0.\]
The target vanishing is derived from actual ideal annihilation, not assumed.

Source: derived here.
-/
theorem originalSplitIdeal_nativeH0_map_zero :
    idealCoefficientNativeCohomologyMapAtHeight PUnit.{1} squareZeroIdeal
      (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero integerUnitBase 0 = 0 :=
  idealCoefficientNativeCohomologyMapAtHeight_eq_zero PUnit.{1} squareZeroIdeal
    (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero integerUnitBase 0
    originalProjectionIdealCoefficient_zero

/-- **The actual original split projection loses native H0 monicity.**
Use \(T,p,I,\varepsilon,G,v,x_\varepsilon\) above. The original ring projection is surjective,
but its actual native degree-zero coefficient map sends \(x_\varepsilon\ne0\) to zero.
Consequently \(H^0(\Phi_p)\) is not injective.

Source: derived here.
-/
theorem originalSplitIdeal_nativeH0_map_not_injective :
    ¬ Function.Injective (idealCoefficientNativeCohomologyMapAtHeight PUnit.{1}
      squareZeroIdeal (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero
      integerUnitBase 0) := by
  intro hinj
  have h :
      idealCoefficientNativeCohomologyMapAtHeight PUnit.{1} squareZeroIdeal
          (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero integerUnitBase 0
          originalEpsilonNativeH0 =
        idealCoefficientNativeCohomologyMapAtHeight PUnit.{1} squareZeroIdeal
          (⊥ : Ideal (ZMod 2)) firstProjection originalProjectionIdealToZero
          integerUnitBase 0 0 := by
    rw [originalSplitIdeal_nativeH0_map_zero] <;> rfl
  exact originalEpsilonNativeH0_nonzero (hinj h)

end MathlibExtTest.SplitIdealNativeH0Control

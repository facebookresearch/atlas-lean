/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealGaugeClassNativeH1Comparison
public import MathlibExtTest.RingTheory.NonzeroIntegerCrossedGaugeSquareZeroControls

/-!
# The original integer ideal cocycle gives a nonzero two-torsion native H1 class

Use the original split square-zero ring T=(ZMod2)⋉(ZMod2), its actual
projection-kernel ideal and epsilon coefficient. The original integer crossed
map n↦n epsilon produces an actual native H1 class, and the original unit lift
retains that class and its nonflat tensor-coefficient obstruction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegerIdealNativeH1Control

open MathlibExt.UnitGroupLiftReconstruction
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExtTest.NonflatSplitRouteCoefficients
open MathlibExtTest.IntegerCrossedGaugeControl
open scoped TensorProduct

local notation "T" => TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- **The original integer crossed coefficient gives a nonzero actual native H1 class.**
Use \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its original ideal \(I\),
\(\varepsilon=(0,1)\ne0\), \(G=\mathrm{Multiplicative}(\mathbb Z)\), and
the trivial original representation \(v\). For \(a(n)=n\varepsilon\),
\[F_v(a)\ne0\quad\text{in the existing native }H^1(\widehat A_v).\]
The actual native projection kernel is the original principal range, while the
original gauge quotient class of \(a\) is nonzero.

Source: derived here.
-/
theorem originalIntegerCrossedNativeH1_nonzero :
    originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon ≠ 0 := by
  intro h
  have hr := (originalCrossedNativeH1Map_eq_zero_iff squareZeroIdeal integerUnitBase
    integerCrossedEpsilon).mp h
  have hq : originalCrossedIdealGaugeClassMap squareZeroIdeal integerUnitBase
      integerCrossedEpsilon = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hr
  exact integerCrossedEpsilon_gaugeClass_nonzero hq

/-- **The original epsilon coefficient is killed by the actual integer scalar two.**
Use the original \(T,I,\varepsilon\) above. Then
\[2\varepsilon=0\quad\text{in }I.\]
The equality uses the original additive structure of the split ring over \(\mathbb Z/2\).

Source: derived here.
-/
theorem originalEpsilon_two_zsmul : (2 : ℤ) • epsilon = 0 := by
  apply Subtype.ext
  change (2 : ℤ) • (TrivSqZeroExt.inr (1 : ZMod 2) : T) = 0
  rw [show (2 : ℤ) = 1 + 1 from rfl, add_zsmul, one_zsmul]
  decide

/-- **The actual native H1 class retains the original two-torsion coefficient.**
Use \(T,I,G,v,a(n)=n\varepsilon\) above. In the existing native H1,
\[2F_v(a)=0.\]
The original pointwise coefficient satisfies \(2a(n)=n(2\varepsilon)=0\),
and the actual additive native projection preserves integer multiples.

Source: derived here.
-/
theorem originalIntegerCrossedNativeH1_two_zsmul :
    (2 : ℤ) • originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon =
      0 := by
  have ha : (2 : ℤ) • integerCrossedEpsilon = 0 := by
    apply Subtype.ext
    funext g
    change (2 : ℤ) • (g.toAdd • epsilon) = 0
    rw [smul_comm (2 : ℤ) g.toAdd epsilon, originalEpsilon_two_zsmul, smul_zero]
  rw [← map_zsmul (originalCrossedNativeH1Map squareZeroIdeal integerUnitBase)
    (2 : ℤ) integerCrossedEpsilon, ha, map_zero]

/-- **The original reconstructed unit lift retains that actual native H1 class.**
Use \(T,I,G,v,a\) above and the actual lift \(m(n)=1+n\varepsilon\).
Then
\[[m]_{\mathrm{native}}=F_v(a).\]
The original coefficient recovery theorem identifies the actual crossed input
of the native projection, so no desired H1 value is assumed.

Source: derived here.
-/
theorem originalIntegerUnitLift_nativeH1 :
    originalUnitLiftNativeH1Class squareZeroIdeal squareZeroIdeal_products
        integerEpsilonUnitLift integerUnitBase
        (actualCrossedCoefficientUnitLift_reduction squareZeroIdeal squareZeroIdeal_products
          integerUnitBase integerCrossedEpsilon.val integerCrossedEpsilon.property.1
          integerCrossedEpsilon.property.2) =
      originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon := by
  apply congrArg (originalCrossedNativeH1Map squareZeroIdeal integerUnitBase)
  apply Subtype.ext
  funext g
  exact actualCrossedCoefficientUnitLift_coefficients squareZeroIdeal squareZeroIdeal_products
    integerUnitBase integerCrossedEpsilon.val integerCrossedEpsilon.property.1
    integerCrossedEpsilon.property.2 g

/-- **The actual native H1 witness and original nonflat coefficient control coexist.**
Use \(T,I,G,v,a,m\) above and \(g=\mathrm{Multiplicative.ofAdd}(1)\).
The actual recovered coefficient \(c=a_{m,v}(g)=\varepsilon\) satisfies
\[F_v(a)\ne0,\qquad c\otimes1\ne0,\qquad
 (1_T\otimes[2])(c\otimes1)=0,\]
while the original integer map \([2]\) is injective. The native H1 class and
the tensor monicity failure are both tied to the same original recovered coefficient.

Source: derived here.
-/
theorem originalIntegerNativeH1_and_nonflat_coefficient :
    let c := actualUnitLiftIdealCoefficient squareZeroIdeal squareZeroIdeal_products
      integerEpsilonUnitLift integerUnitBase (actualCrossedCoefficientUnitLift_reduction
        squareZeroIdeal squareZeroIdeal_products integerUnitBase integerCrossedEpsilon.val
        integerCrossedEpsilon.property.1 integerCrossedEpsilon.property.2)
      (Multiplicative.ofAdd (1 : ℤ))
    originalCrossedNativeH1Map squareZeroIdeal integerUnitBase integerCrossedEpsilon ≠ 0 ∧
      c.val ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 ∧
      (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) (c.val ⊗ₜ[ℤ] (1 : ℤ)) = 0 ∧
      Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  exact ⟨originalIntegerCrossedNativeH1_nonzero, integerEpsilonUnitLift_recovered_tensor_nonflat⟩

end MathlibExtTest.IntegerIdealNativeH1Control

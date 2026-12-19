/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCrossedQuotientUnitGaugeClassAction
public import MathlibExtTest.RingTheory.NonflatSquareZeroSplitRouteCoefficientControls

/-!
# Original nonzero integer crossed class and its square-zero unit lift retain nonflat coefficients

In the actual native split ring T=(ZMod2)⋉(ZMod2), the original ideal coefficient
ε=(0,1) gives the integer crossed homomorphism n↦nε. Its original unit lift is
nonzero modulo kernel-unit gauge, and its recovered coefficient has a genuine
integer-two tensor monicity obstruction supplied by the published original example.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegerCrossedGaugeControl

open MathlibExt.UnitGroupLiftReconstruction MathlibExt.SquareZeroBoundary
open MathlibExtTest.NonflatSplitRouteCoefficients
open scoped TensorProduct

local notation "T" => TrivSqZeroExt (ZMod 2) (ZMod 2)
local notation "G" => Multiplicative ℤ

/-- **The original integer group has the actual trivial base unit representation.**
Use the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual
projection-kernel square-zero ideal \(I\), and \(G=\mathrm{Multiplicative}(\mathbb Z)\).
The actual original base representation is
\[v:G\to T^\times,\qquad v(n)=1.\]
The multiplicative identity of \(G\) represents the original integer zero.

Source: derived here.
-/
def integerUnitBase : G →* Tˣ := 1

/-- **The original nonzero square-zero coefficient gives an actual integer crossed map.**
Use the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual first-projection kernel
\(I\), the group \(G=\mathrm{Multiplicative}(\mathbb Z)\), and the trivial unit representation
\(v:G\to T^\times\). The original coefficient is \(\varepsilon=(0,1)\in I\), with
\(a(n)=n\varepsilon\) and reconstructed lift \(m(n)=1+n\varepsilon\).
For original \(n\in\mathbb Z\),
\[a(n)=n\varepsilon\in I.\]
The original trivial conjugation action makes \(a\) an actual element of \(Z_v\).

Source: derived here.
-/
def integerCrossedEpsilon :
    originalCrossedIdealCoefficientAddSubgroup squareZeroIdeal integerUnitBase := by
  refine ⟨fun x => x.toAdd • epsilon, ?_, ?_⟩
  · change (0 : ℤ) • epsilon = 0
    exact zero_zsmul epsilon
  · intro x y
    change (x.toAdd + y.toAdd) • epsilon =
      x.toAdd • epsilon + unitIdealConjugation squareZeroIdeal (1 : Tˣ) (y.toAdd • epsilon)
    rw [unitIdealConjugation_one]
    exact add_zsmul _ _ _

/-- **The actual original integer crossed coefficient is nonzero at the original generator.**
Use the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual first-projection kernel
\(I\), the group \(G=\mathrm{Multiplicative}(\mathbb Z)\), and the trivial unit representation
\(v:G\to T^\times\). The original coefficient is \(\varepsilon=(0,1)\in I\), with
\(a(n)=n\varepsilon\) and reconstructed lift \(m(n)=1+n\varepsilon\).

Source: derived here.
-/
theorem integerCrossedEpsilon_nonzero : integerCrossedEpsilon ≠ 0 := by
  intro h
  have hx := congrArg
    (fun a : originalCrossedIdealCoefficientAddSubgroup squareZeroIdeal integerUnitBase =>
      a.val (Multiplicative.ofAdd (1 : ℤ))) h
  change (1 : ℤ) • epsilon = 0 at hx
  exact epsilon_nonzero (by simpa only [one_zsmul] using hx)

/-- **The actual principal coefficient vanishes for the original trivial base action.**
Use the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual first-projection kernel
\(I\), the group \(G=\mathrm{Multiplicative}(\mathbb Z)\), and the trivial unit representation
\(v:G\to T^\times\). The original coefficient is \(\varepsilon=(0,1)\in I\), with
\(a(n)=n\varepsilon\) and reconstructed lift \(m(n)=1+n\varepsilon\).

Source: derived here.
-/
theorem integerPrincipalCrossedCoefficient_zero (b : squareZeroIdeal) :
    principalCrossedIdealCoefficientAddMap squareZeroIdeal integerUnitBase b = 0 := by
  apply Subtype.ext
  funext x
  change b - unitIdealConjugation squareZeroIdeal (1 : Tˣ) b = 0
  rw [unitIdealConjugation_one]
  exact sub_self b

/-- **The original integer crossed coefficient has a genuinely nonzero gauge quotient class.**
Use the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual first-projection kernel
\(I\), the group \(G=\mathrm{Multiplicative}(\mathbb Z)\), and the trivial unit representation
\(v:G\to T^\times\). The original coefficient is \(\varepsilon=(0,1)\in I\), with
\(a(n)=n\varepsilon\) and reconstructed lift \(m(n)=1+n\varepsilon\).

Source: derived here.
-/
theorem integerCrossedEpsilon_gaugeClass_nonzero :
    originalCrossedIdealGaugeClassMap squareZeroIdeal integerUnitBase integerCrossedEpsilon ≠
      0 := by
  intro h
  have hr : integerCrossedEpsilon ∈
      (principalCrossedIdealCoefficientAddMap squareZeroIdeal integerUnitBase).range :=
    (QuotientAddGroup.eq_zero_iff integerCrossedEpsilon).mp h
  obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.mp hr
  rw [integerPrincipalCrossedCoefficient_zero] at hb
  exact integerCrossedEpsilon_nonzero hb.symm

/-- **The actual original integer crossed map reconstructs a nontrivial unit-group lift.**
Use the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual first-projection kernel
\(I\), the group \(G=\mathrm{Multiplicative}(\mathbb Z)\), and the trivial unit representation
\(v:G\to T^\times\). The original coefficient is \(\varepsilon=(0,1)\in I\), with
\(a(n)=n\varepsilon\) and reconstructed lift \(m(n)=1+n\varepsilon\).
The actual original reconstructed group map is
\[m(n)=(1+n\varepsilon)v(n)=1+n\varepsilon\in T^\times.\]
The unit values and inverse coefficients come from the original native kernel-unit equivalence.

Source: derived here.
-/
def integerEpsilonUnitLift : G →* Tˣ :=
  actualCrossedCoefficientUnitLift squareZeroIdeal squareZeroIdeal_products integerUnitBase
    integerCrossedEpsilon.val integerCrossedEpsilon.property.1 integerCrossedEpsilon.property.2

/-- **The actual integer lift retains the original nonzero epsilon unit at its generator.**
Use the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual first-projection kernel
\(I\), the group \(G=\mathrm{Multiplicative}(\mathbb Z)\), and the trivial unit representation
\(v:G\to T^\times\). The original coefficient is \(\varepsilon=(0,1)\in I\), with
\(a(n)=n\varepsilon\) and reconstructed lift \(m(n)=1+n\varepsilon\).
Then
\[m(g)=1+\varepsilon=\mathrm{epsilonUnit}.\]
The conclusion compares original native unit values, not an assumed model isomorphism.

Source: derived here.
-/
theorem integerEpsilonUnitLift_generator :
    integerEpsilonUnitLift (Multiplicative.ofAdd (1 : ℤ)) = epsilonUnit := by
  change (squareZeroIdealKernelUnitsEquiv squareZeroIdeal squareZeroIdeal_products
    (Multiplicative.ofAdd ((1 : ℤ) • epsilon))).val * 1 = epsilonUnit
  rw [one_zsmul, mul_one]

/-- **The recovered original integer-lift coefficient retains the nonzero epsilon value.**
Use the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual first-projection kernel
\(I\), the group \(G=\mathrm{Multiplicative}(\mathbb Z)\), and the trivial unit representation
\(v:G\to T^\times\). The original coefficient is \(\varepsilon=(0,1)\in I\), with
\(a(n)=n\varepsilon\) and reconstructed lift \(m(n)=1+n\varepsilon\).

Source: derived here.
-/
theorem integerEpsilonUnitLift_recovered_generator :
    actualUnitLiftIdealCoefficient squareZeroIdeal squareZeroIdeal_products integerEpsilonUnitLift
      integerUnitBase (actualCrossedCoefficientUnitLift_reduction squareZeroIdeal
        squareZeroIdeal_products integerUnitBase integerCrossedEpsilon.val
        integerCrossedEpsilon.property.1 integerCrossedEpsilon.property.2)
      (Multiplicative.ofAdd (1 : ℤ)) = epsilon := by
  have h := actualCrossedCoefficientUnitLift_coefficients squareZeroIdeal squareZeroIdeal_products
    integerUnitBase integerCrossedEpsilon.val integerCrossedEpsilon.property.1
    integerCrossedEpsilon.property.2 (Multiplicative.ofAdd (1 : ℤ))
  simpa only [integerCrossedEpsilon, one_zsmul] using h

/-- **The actual recovered unit-lift coefficient has an original nonflat tensor obstruction.**
Use the original ring \(T=(\mathbb Z/2)\ltimes(\mathbb Z/2)\), its actual first-projection kernel
\(I\), the group \(G=\mathrm{Multiplicative}(\mathbb Z)\), and the trivial unit representation
\(v:G\to T^\times\). The original coefficient is \(\varepsilon=(0,1)\in I\), with
\(a(n)=n\varepsilon\) and reconstructed lift \(m(n)=1+n\varepsilon\).
Thus the coefficient of this genuine nonzero gauge class retains the published nonflat control.

Source: derived here.
-/
theorem integerEpsilonUnitLift_recovered_tensor_nonflat :
    let c := actualUnitLiftIdealCoefficient squareZeroIdeal squareZeroIdeal_products
      integerEpsilonUnitLift integerUnitBase (actualCrossedCoefficientUnitLift_reduction
        squareZeroIdeal squareZeroIdeal_products integerUnitBase integerCrossedEpsilon.val
        integerCrossedEpsilon.property.1 integerCrossedEpsilon.property.2)
      (Multiplicative.ofAdd (1 : ℤ))
    c.val ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 ∧
      (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor T) (c.val ⊗ₜ[ℤ] (1 : ℤ)) = 0 ∧
      Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  dsimp only
  rw [integerEpsilonUnitLift_recovered_generator]
  exact ⟨epsilonTensor_nonzero, integerTwo_epsilonTensor_zero, integerTwo_original_injective⟩

end MathlibExtTest.IntegerCrossedGaugeControl

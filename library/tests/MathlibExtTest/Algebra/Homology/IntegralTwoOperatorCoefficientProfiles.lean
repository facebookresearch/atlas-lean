/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorDiagramCoefficientZeroCriteria
public import MathlibExt.Algebra.Homology.OperatorExactDiagramCoefficientComposition
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.Ring

/-!
# Two actual integral operators distinguish a zero and nonzero quotient coefficient

A finite two-object diagram has zero arrows and operators two and four.
The original coefficient two is monic on both integral carriers. Its native
cokernel map vanishes at one endpoint and is nonzero at the other.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegralTwoOperatorCoefficient

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

local notation "V" => ModuleCat.of ℤ ℤ

/-- **The finite integral coefficient diagram has two zero arrows.**
Let \(V=\mathbb Z\) over \(\mathbb Z\). The native parallel-pair diagram
\(F=(V\overset{0,0}{\rightrightarrows}V)\) allows independently specified endpoint operators.

Source: derived here.
-/
def zeroArrowDiagram : WalkingParallelPair ⥤ ModuleCat ℤ := parallelPair (0 : V ⟶ V) 0

/-- **The actual endpoint operators are multiplication by two and four.**
For \(F\) above, the natural endomorphism \(b\) has \(b_0(r)=2r\) and
\(b_1(r)=4r\). Both original squares hold because the diagram arrows are zero.

Source: derived here.
-/
def twoFourOperator : zeroArrowDiagram ⟶ zeroArrowDiagram :=
  parallelPairHom 0 0 0 0 (ModuleCat.ofHom ((2 : ℤ) • LinearMap.id))
    (ModuleCat.ofHom ((4 : ℤ) • LinearMap.id)) (by simp) (by simp)

/-- **The original coefficient is multiplication by two at both endpoints.**
For \(F\), define \(u=2\,\mathrm{id}_F\). It acts by \(u_j(r)=2r\)
on the actual integral carrier, without replacing either endpoint operator.

Source: derived here.
-/
def twoCoefficient : zeroArrowDiagram ⟶ zeroArrowDiagram := (2 : ℤ) • 𝟙 zeroArrowDiagram

/-- **The actual coefficient intertwines both independent endpoint operators.**
For \(b_0=2\), \(b_1=4\), and \(u_j=2\), integer associativity gives
\(bu=ub\), as a native natural-transformation equation.

Source: derived here.
-/
theorem twoCoefficient_intertwines : twoFourOperator ≫ twoCoefficient =
    twoCoefficient ≫ twoFourOperator := by
  apply NatTrans.ext'
  funext j
  cases j
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
  · change (2 : ℤ) * (2 * r) = 2 * (2 * r)
    rfl
  · change (2 : ℤ) * (4 * r) = 4 * (2 * r)
    ring

/-- **The actual native cokernel coefficient map is retained.**
For the original \(F,b,u\), let \(\overline u=C(u)\) be the native cokernel
map. Its endpoint carriers are the native cokernels of two and four.

Source: derived here.
-/
def quotientCoefficient : cokernel twoFourOperator ⟶ cokernel twoFourOperator :=
  cokernel.map twoFourOperator twoFourOperator twoCoefficient twoCoefficient
    twoCoefficient_intertwines

/-- **The original quotient coefficient is zero at the operator-two endpoint.**
At zero, \(u_0=b_0=2\), so the native projection kills the original
coefficient values. Hence the actual \(\overline u_0\) is zero on its native cokernel.

Source: derived here.
-/
theorem quotientCoefficient_zero_endpoint :
    quotientCoefficient.app WalkingParallelPair.zero = 0 := by
  apply (cancel_epi ((cokernel.π twoFourOperator).app WalkingParallelPair.zero)).mp
  have hs := cokernelIntertwiner_component_square twoFourOperator twoFourOperator
    twoCoefficient twoCoefficient_intertwines WalkingParallelPair.zero
  change (cokernel.π twoFourOperator).app WalkingParallelPair.zero ≫
    (cokernel.map twoFourOperator twoFourOperator twoCoefficient twoCoefficient
      twoCoefficient_intertwines).app WalkingParallelPair.zero =
        (cokernel.π twoFourOperator).app WalkingParallelPair.zero ≫ 0
  rw [hs, comp_zero]
  have hz := NatTrans.congr_app (cokernel.condition twoFourOperator) WalkingParallelPair.zero
  simpa [twoCoefficient, twoFourOperator] using hz

/-- **The operator-four endpoint retains the original coefficient value two.**
For \(q=1\in F_1=\mathbb Z\), the original value \(u_1(q)=2\) does not
lie in \(\operatorname{range}(b_1)=4\mathbb Z\); no integer solves \(4r=2\).

Source: derived here.
-/
theorem two_value_not_in_four_range : twoCoefficient.app WalkingParallelPair.one (1 : ℤ) ∉
    (twoFourOperator.app WalkingParallelPair.one).hom.range := by
  rintro ⟨r, hr⟩
  change (4 : ℤ) * r = 2 at hr
  omega

/-- **The actual native quotient coefficient is globally nonzero.**
The original endpoint-one value \(2\notin4\mathbb Z\) gives
\(\overline u\ne0\), even though its endpoint-zero component is zero.

Source: derived here.
-/
theorem quotientCoefficient_nonzero : quotientCoefficient ≠ 0 :=
  cokernelIntertwiner_ne_zero_of_value twoFourOperator twoFourOperator twoCoefficient
    twoCoefficient_intertwines WalkingParallelPair.one (1 : ℤ) two_value_not_in_four_range

/-- **The actual operator-four unit class has nonzero transported value.**
Let \(q=(\pi_b)_1(1)\). Its native image under \(\overline u_1\) has
chart value \([2]\in\mathbb Z/4\mathbb Z\), which is nonzero.

Source: derived here.
-/
theorem quotientCoefficient_unit_value_nonzero :
    quotientCoefficient.app WalkingParallelPair.one
      ((cokernel.π twoFourOperator).app WalkingParallelPair.one (1 : ℤ)) ≠ 0 := by
  intro hq
  have hs := congrArg (fun f : zeroArrowDiagram.obj WalkingParallelPair.one ⟶
      (cokernel twoFourOperator).obj WalkingParallelPair.one => f (1 : ℤ))
    (cokernelIntertwiner_component_square twoFourOperator twoFourOperator
      twoCoefficient twoCoefficient_intertwines WalkingParallelPair.one)
  change quotientCoefficient.app WalkingParallelPair.one
    ((cokernel.π twoFourOperator).app WalkingParallelPair.one (1 : ℤ)) =
      (cokernel.π twoFourOperator).app WalkingParallelPair.one
        (twoCoefficient.app WalkingParallelPair.one (1 : ℤ)) at hs
  rw [hq] at hs
  exact two_value_not_in_four_range
    ((cokernel_project_eq_zero_iff zeroArrowDiagram twoFourOperator
      WalkingParallelPair.one _).mp hs.symm)

end MathlibExtTest.IntegralTwoOperatorCoefficient

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.ScalarThreeNaturalPowerActionData
public import MathlibExt.Algebra.Homology.ActionCentralDefectRangeCokernelFunctor
public import MathlibExt.Algebra.Homology.ActionSelectedLoopFiberCoefficientCriteria
public import MathlibExtTest.LinearAlgebra.TensorProduct.IntegralRangeTwoTensorInclusionLoss
meta import Lean.Elab.Tactic.Omega

/-!
# Actual exact coefficient functors retain maps lost by original quotient functors

The integer scalar-two coefficient is monic but vanishes on the selected
defect quotient. Its full native exact-diagram map remains nonzero. The
torsion map to the trivial action is retained and remains nonmonic after full transport.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ScalarThreeAction

open CategoryTheory CategoryTheory.Limits MathlibExt.ActionCentralLoop MathlibExt.OperatorDiagram

local notation "M" => Multiplicative ℕ
local notation "g" => Multiplicative.ofAdd 1
local notation "U" => Action.forget (ModuleCat.{0} ℤ) M
local notation "θ" => (selectedLoopDefectFamily g : U ⟶ U)
local notation "KR" => (centralDefectKernelRangeFunctor g naturalPowerGenerator_central :
  Action (ModuleCat.{0} ℤ) M ⥤ SingleObj M ⥤ ShortComplex (ModuleCat.{0} ℤ))

/-- **The actual integer coefficient scalar two is monic in the native action category.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

For the scalar-three integer action \(X\), the carrier map \(2r\) is
injective. Native action hom extensionality then gives \(\operatorname{Mono}(f)\).

Source: derived here.
-/
theorem integerCoefficientTwo_mono : Mono integerCoefficientTwo := by
  have hi : Function.Injective integerCoefficientTwo.hom := by
    intro x y h
    change (2 : ℤ) * x = 2 * y at h
    omega
  letI : Mono integerCoefficientTwo.hom := (ModuleCat.mono_iff_injective _).mpr hi
  constructor
  intro Z p q h
  apply Action.hom_ext
  apply (cancel_mono integerCoefficientTwo.hom).mp
  exact congrArg (fun f : Z ⟶ integerAction => f.hom) h

/-- **The original selected-defect unit class is nonzero.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

For \(D_g(X)=2\,\mathrm{id}_{\mathbb Z}\), the native parameter quotient class
\(q=(\pi_\theta)_X(1)\) is nonzero, by the retained original range-two unit test.

Source: derived here.
-/
theorem integerDefect_unit_class_nonzero :
    (cokernel.π θ).app integerAction (1 : ℤ) ≠ 0 := by
  intro h
  have hr := (cokernel_project_eq_zero_iff U θ integerAction (1 : ℤ)).mp h
  rw [integerAction_defect] at hr
  change (1 : ℤ) ∈ LinearMap.range IntegralRangeTwoTensorInclusion.b at hr
  exact IntegralRangeTwoTensorInclusion.q_nonzero (Submodule.Quotient.mk_eq_zero.mpr hr)

/-- **The actual monic coefficient is zero on its native selected-defect quotient.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

For \(f(r)=2r\), every original coefficient value lies in \(\operatorname{range}D_g(X)\).
The actual quotient functor therefore satisfies \(Q_g(f)=0\), despite \(f\) monic.

Source: derived here.
-/
theorem integerCoefficientTwo_quotient_zero : (cokernel θ).map integerCoefficientTwo = 0 := by
  apply (selectedLoopCokernel_coefficient_eq_zero_iff g integerCoefficientTwo).mpr
  intro x
  rw [integerAction_defect]
  exact ⟨x, rfl⟩

/-- **The selected-loop quotient functor does not preserve this original monic coefficient.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

The native quotient map is zero and kills the original \(q\ne0\); hence
\(Q_g(f)\) is not monic, on the actual original quotient carrier.

Source: derived here.
-/
theorem integerCoefficientTwo_quotient_not_mono :
    ¬ Mono ((cokernel θ).map integerCoefficientTwo) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).mp h
  apply integerDefect_unit_class_nonzero
  apply hi
  rw [integerCoefficientTwo_quotient_zero] <;> rfl

/-- **The full native kernel/range coefficient functor retains the original map.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

The actual scalar-two \(f\ne0\) has a nonzero full native exact-diagram map
\(\mathrm{KR}_g(f)\), by its original middle component on the integer unit.

Source: derived here.
-/
theorem integerCoefficientTwo_full_nonzero : KR.map integerCoefficientTwo ≠ 0 := by
  intro h
  have hv := congrArg (fun f : KR.obj integerAction ⟶ KR.obj integerAction =>
    (f.app PUnit.unit).τ₂ (1 : ℤ)) h
  change (2 : ℤ) = 0 at hv
  omega

/-- **The actual torsion coefficient to the trivial action survives the full native functor.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

For \(p:T\to Y\), the original unit value \(4\ne0\) is retained by the
native middle component, so \(\mathrm{KR}_g(p)\ne0\).

Source: derived here.
-/
theorem torsionCoefficientFour_full_nonzero : KR.map torsionCoefficientFour ≠ 0 := by
  intro h
  have hv := congrArg (fun f : KR.obj torsionAction ⟶ KR.obj trivialTorsionAction =>
    (f.app PUnit.unit).τ₂ (1 : ZMod 8)) h
  exact (by decide : torsionCoefficientFour.hom (1 : ZMod 8) ≠ (0 : ZMod 8)) hv

/-- **The retained nonzero scalar-two torsion coefficient has nonzero full image.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

The native faithful functor keeps \(a\ne0\) as \(\mathrm{KR}_g(a)\ne0\),
on the original exact-diagram middle carrier.

Source: derived here.
-/
theorem torsionCoefficientTwo_full_nonzero : KR.map torsionCoefficientTwo ≠ 0 := by
  intro h
  apply torsionCoefficientTwo_nonzero
  apply KR.map_injective
  simpa only [Functor.map_zero] using h

/-- **The original nonmonic coefficient remains nonmonic under full exact-diagram transport.**
Work over \(\mathbb Z\), with \(M=\operatorname{Multiplicative}\mathbb N\),
\(g=\operatorname{ofAdd}(1)\), and the original scalar-three power actions on \(\mathbb Z\) and
\(\mathbb Z/8\). The target torsion action is native trivial.

The actual \(\mathrm{KR}_g(a)\ne0\) is killed by \(\mathrm{KR}_g(p)\), because
the genuine coefficient functor preserves the original equation \(ap=0\).
Thus the transported map remains nonmonic without an assumed outcome.

Source: derived here.
-/
theorem torsionCoefficientFour_full_not_mono : ¬ Mono (KR.map torsionCoefficientFour) := by
  intro h
  letI := h
  apply torsionCoefficientTwo_full_nonzero
  apply (cancel_mono (KR.map torsionCoefficientFour)).mp
  rw [← KR.map_comp, torsionCoefficientTwo_comp_four_zero, Functor.map_zero, zero_comp]

end MathlibExtTest.ScalarThreeAction

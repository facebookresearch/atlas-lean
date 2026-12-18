/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Native original operator kernel/range/cokernel exact sequences

The native shortComplexKer of the actual range restriction and quotient map
provides the two short exact sequences. Native equal-submodule equivalences
retain their original kernel and range sources. No new sequence factory or
tensor-exactness premise is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vC

namespace MathlibExt.PiOperatorExact

open CategoryTheory

variable {R : Type uR} [Ring R] {C : Type vC} [AddCommGroup C] [Module R C]

/-- **The actual operator kernel is the native range-restriction kernel.**
For \(b\in\operatorname{End}_R C\), native rangeRestrict sends \(C\) onto
\(\operatorname{range}b\). Its kernel equals \(\ker b\), so the canonical
equal-submodule equivalence identifies the original source without changing elements.

Source: derived here.
-/
def operatorKernelRangeSourceIso (b : Module.End R C) :
    b.ker ≃ₗ[R] b.rangeRestrict.ker :=
  Submodule.ofEq _ _ (LinearMap.ker_rangeRestrict b).symm

/-- **Original kernel/range sequence is the native short exact sequence.**
For a ring \(R\), a \(C\)-carrier in its own universe, and \(b\in\operatorname{End}_R C\),
the native sequence \(\ker(b.\mathrm{rangeRestrict})\to C\to\operatorname{range}b\)
is short exact. The source is the original \(\ker b\) through the earned equality.

Source: derived here.
-/
theorem operatorKernelRange_shortExact (b : Module.End R C) :
    b.rangeRestrict.shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer (LinearMap.surjective_rangeRestrict b)

/-- **The original range is the native quotient-map kernel.**
For \(b\in\operatorname{End}_R C\), put \(p=\operatorname{range}b\).
The native equality \(\ker(p.\mathrm{mkQ})=p\) gives the actual original
range-source equivalence \(p\simeq_R\ker(p.\mathrm{mkQ})\).

Source: derived here.
-/
def operatorRangeCokernelSourceIso (b : Module.End R C) :
    b.range ≃ₗ[R] b.range.mkQ.ker :=
  Submodule.ofEq _ _ (Submodule.ker_mkQ b.range).symm

/-- **Original range/cokernel sequence is the native short exact sequence.**
For the same \(b\) and \(p=\operatorname{range}b\), the native
\(\ker(p.\mathrm{mkQ})\to C\to C/p\) sequence is short exact.
The source equivalence retains the original range inclusion; no flatness is used.

Source: derived here.
-/
theorem operatorRangeCokernel_shortExact (b : Module.End R C) :
    b.range.mkQ.shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer b.range.mkQ_surjective

/-- **Kernel-source identification retains the original carrier element.**
For \(q\in\ker b\), the original range-restriction source equivalence has
underlying element \(q\in C\). Thus the native exact-sequence source map is unchanged.

Source: derived here.
-/
@[simp]
theorem operatorKernelRangeSourceIso_value (b : Module.End R C) (q : b.ker) :
    (operatorKernelRangeSourceIso b q : C) = q :=
  Submodule.coe_ofEq_apply _ _ _ _

/-- **Range-source identification retains the original carrier element.**
For \(q\in\operatorname{range}b\), the source identification with
\(\ker((\operatorname{range}b).\mathrm{mkQ})\) has the same underlying \(q\in C\).

Source: derived here.
-/
@[simp]
theorem operatorRangeCokernelSourceIso_value (b : Module.End R C) (q : b.range) :
    (operatorRangeCokernelSourceIso b q : C) = q :=
  Submodule.coe_ofEq_apply _ _ _ _

end MathlibExt.PiOperatorExact

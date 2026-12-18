/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientRange

/-!
# Original indexed coefficient-action cokernel charts

The earned original range-image equality gives a native quotient equivalence.
The original dependent-Pi quotient chart then identifies the actual operator
cokernel with the product of the actual component cokernels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vN

namespace MathlibExt.PiRelationRange

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Earned original indexed coefficient-action cokernel chart.**
For \(A_i:P_i\to_R N_i\), \(x_i\in\operatorname{relationEndPairs}(A_i)\),
the original quotients \(C_\Pi,C_i\) and actual actions \(b_\Pi,b_i\),
the original chart gives \(C_\Pi/\operatorname{range} b_\Pi
\simeq_R\prod_i(C_i/\operatorname{range} b_i)\).
The construction uses the earned range-image equality and native quotient equivalences.

Source: derived here.
-/
def piRelationCoefficientCokernelChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ⧸
      LinearMap.range (relationQuotientEnd (piRelationPair A x))) ≃ₗ[R]
      ∀ i, (N i ⧸ LinearMap.range (A i)) ⧸
        LinearMap.range (relationQuotientEnd (x i)) :=
  Submodule.Quotient.equiv _ _ (piRelationQuotientChart A)
    (piRelationCoefficientRange_image A x) ≪≫ₗ
    piRelationQuotientChart (fun i => relationQuotientEnd (x i))

/-- **Original operator cokernel chart retains its original quotient representative.**
Let \(q\in C_\Pi\) and let \(c:C_\Pi\simeq_R\prod_iC_i\) be the original
quotient chart. The actual cokernel chart sends \([q]\) to \(([c(q)_i])_i\),
with each bracket denoting the original quotient by \(\operatorname{range} b_i\).

Source: derived here.
-/
@[simp]
theorem piRelationCoefficientCokernelChart_mk (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i))
    (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) :
    piRelationCoefficientCokernelChart A x (Submodule.Quotient.mk q) =
      fun i => Submodule.Quotient.mk (piRelationQuotientChart A q i) := by
  simp only [piRelationCoefficientCokernelChart, LinearEquiv.trans_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, piRelationQuotientChart_mk]

end MathlibExt.PiRelationRange

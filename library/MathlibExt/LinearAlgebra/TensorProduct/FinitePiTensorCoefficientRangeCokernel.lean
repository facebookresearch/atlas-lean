/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientCokernel
public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiRelationTensorKernels

/-!
# Actual finite tensor coefficient ranges and cokernel charts

The earned finite tensor quotient chart transports the actual tensorized
operator range. A native quotient equivalence and the original component Pi
quotient chart then identify its actual cokernel and ordinary power cokernels.
This does not assert exactness of tensoring the original operator sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI vM vP vN

namespace MathlibExt.PiRelationRange

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} [Finite I]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **The earned finite tensor chart transports the actual operator range.**
Let \(A_i:P_i\to_R N_i\), \(x_i\in\operatorname{relationEndPairs}(A_i)\), and
\(M\) be an \(R\)-module, with \(I\) finite. Put
\(Q_i=(M\otimes_R N_i)/J_i\) and \(Q_\Pi=(M\otimes_R\prod_iN_i)/J_\Pi\),
where each \(J\) is the actual image of tensoring its original relation-range
inclusion. Let \(c_M:Q_\Pi\simeq_R\prod_iQ_i\) be the earned finite tensor chart,
\(T_\Pi=\operatorname{tensorRelationEnd}(M,\Phi(x))\), and
\(T_i=\operatorname{tensorRelationEnd}(M,x_i)\). Then
\((\operatorname{range}T_\Pi).\mathrm{map}(c_M)=\operatorname{range}(\prod_iT_i)\).

Source: derived here.
-/
theorem finitePiTensorCoefficientRange_image (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (LinearMap.range (tensorRelationEnd M (piRelationPair A x))).map
        (finitePiTensorQuotientChart M A).toLinearMap =
      LinearMap.range (LinearMap.piMap (fun i => tensorRelationEnd M (x i))) := by
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨q, ⟨z, rfl⟩, hv⟩
    refine ⟨finitePiTensorQuotientChart M A z, ?_⟩
    exact (LinearMap.congr_fun (finitePiTensorQuotientChart_action (M := M) A x) z).symm.trans hv
  · rintro ⟨u, hu⟩
    let z := (finitePiTensorQuotientChart M A).symm u
    refine ⟨tensorRelationEnd M (piRelationPair A x) z, ⟨z, rfl⟩, ?_⟩
    calc
      finitePiTensorQuotientChart M A (tensorRelationEnd M (piRelationPair A x) z) =
          LinearMap.piMap (fun i => tensorRelationEnd M (x i))
            (finitePiTensorQuotientChart M A z) :=
        LinearMap.congr_fun (finitePiTensorQuotientChart_action (M := M) A x) z
      _ = v := by
        dsimp only [z]
        rw [LinearEquiv.apply_symm_apply]
        exact hu

/-- **Original cokernel chart of the actual finite tensorized operator.**
For the original finite tensor quotients and actions above, native quotient
transport of the earned range-image equality gives
\(Q_\Pi/\operatorname{range}T_\Pi\simeq_R
\prod_i(Q_i/\operatorname{range}T_i)\).
Both sides are cokernels of the actual tensorized actions, not asserted tensor
images of the original operator cokernels.

Source: derived here.
-/
def finitePiTensorCoefficientCokernelChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (((M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) ⧸
      LinearMap.range (tensorRelationEnd M (piRelationPair A x))) ≃ₗ[R]
    ∀ i, ((M ⊗[R] N i) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A i))) ⧸
        LinearMap.range (tensorRelationEnd M (x i)) :=
  Submodule.Quotient.equiv _ _ (finitePiTensorQuotientChart M A)
    (finitePiTensorCoefficientRange_image (M := M) A x) ≪≫ₗ
    piRelationQuotientChart (fun i => tensorRelationEnd M (x i))

/-- **Actual tensorized cokernel chart retains its original tensor quotient class.**
For \(q\in Q_\Pi\) in the original coefficient-range quotient,
the finite tensorized cokernel chart sends \([q]\) to
\(([c_M(q)_i])_i\), with each bracket taken modulo the actual \(\operatorname{range}T_i\).

Source: derived here.
-/
@[simp]
theorem finitePiTensorCoefficientCokernelChart_mk (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i))
    (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) :
    finitePiTensorCoefficientCokernelChart (M := M) A x (Submodule.Quotient.mk q) =
      fun i => Submodule.Quotient.mk (finitePiTensorQuotientChart M A q i) := by
  simp only [finitePiTensorCoefficientCokernelChart, LinearEquiv.trans_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, piRelationQuotientChart_mk]

/-- **Actual finite tensor operator power cokernels have their earned component chart.**
Fix \(n\in\mathbb N\) for the original finite presentations and paired actions.
Ordinary relation-pair and tensor End powers give
\(Q_\Pi/\operatorname{range}(T_\Pi^n)\simeq_R
\prod_i(Q_i/\operatorname{range}(T_i^n))\).
No nilpotence, flatness or tensor exactness premise is introduced.

Source: derived here.
-/
def finitePiTensorCoefficientPowerCokernelChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) (n : ℕ) :
    (((M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) ⧸
      LinearMap.range ((tensorRelationEnd M (piRelationPair A x)) ^ n)) ≃ₗ[R]
    ∀ i, ((M ⊗[R] N i) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A i))) ⧸
        LinearMap.range ((tensorRelationEnd M (x i)) ^ n) := by
  simpa only [piRelationPair_pow, tensorRelationEnd_pow] using
    finitePiTensorCoefficientCokernelChart (M := M) A (fun i => x i ^ n)

end MathlibExt.PiRelationRange

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiRelationTensorChart
public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientKernels

/-!
# Actual finite indexed tensor coefficient kernels

The original tensor quotient actions admit a finite indexed kernel chart. It comes from native submodule restriction of the proved finite tensor chart; coefficient flatness is not assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI vM vP vN

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} [Finite I]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Finite indexed tensor-action kernel is the original chart comap.**

Let R be commutative, I finite, M,P_i,N_i be R-modules and A_i:P_i→_R N_i. Put J_i=range(1_M⊗(range
A_i).subtype), Q_i=(M⊗_R N_i)/J_i and Q_Π=(M⊗_RΠ_i N_i)/range(1_M⊗(range A_Π).subtype). The index,
ring and module carrier universes are independent. Let x_i∈relationEndPairs(A_i),
T_i=tensorRelationEnd M x_i, T_Π=tensorRelationEnd M Φ(x) and c=finitePiTensorQuotientChart M A.

ker T_Π=(ker(Π_i T_i)).comap(c). This is a statement about the original coefficient-range quotients.

Source: derived here.
-/
theorem finitePiTensorKernel_comap (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (tensorRelationEnd M (piRelationPair A x)).ker =
      (LinearMap.piMap (fun i => tensorRelationEnd M (x i))).ker.comap
        (finitePiTensorQuotientChart M A).toLinearMap := by
  apply Submodule.ext
  intro q
  change tensorRelationEnd M (piRelationPair A x) q = 0 ↔
    LinearMap.piMap (fun i => tensorRelationEnd M (x i))
      (finitePiTensorQuotientChart M A q) = 0
  have h := LinearMap.congr_fun (finitePiTensorQuotientChart_action (M := M) A x) q
  constructor
  · intro hq
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, map_zero] using h.symm
  · intro hq
    apply (finitePiTensorQuotientChart M A).injective
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, map_zero] using h

/-- **Earned finite indexed chart of actual tensor-action kernels.**

Let R be commutative, I finite, M,P_i,N_i be R-modules and A_i:P_i→_R N_i. Put J_i=range(1_M⊗(range
A_i).subtype), Q_i=(M⊗_R N_i)/J_i and Q_Π=(M⊗_RΠ_i N_i)/range(1_M⊗(range A_Π).subtype). The index,
ring and module carrier universes are independent. Let x_i∈relationEndPairs(A_i),
T_i=tensorRelationEnd M x_i and T_Π=tensorRelationEnd M Φ(x).

κ_{M,Π}:ker T_Π≃_RΠ_i ker T_i is the native restriction of the finite tensor quotient chart and the
original kernel-coordinate equivalence.

Source: derived here.
-/
def finitePiTensorKernelChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (tensorRelationEnd M (piRelationPair A x)).ker ≃ₗ[R]
      ∀ i, (tensorRelationEnd M (x i)).ker :=
  Submodule.ofEq _ _ (finitePiTensorKernel_comap (M := M) A x) ≪≫ₗ
    (finitePiTensorQuotientChart M A).ofSubmodule'
      (LinearMap.piMap (fun i => tensorRelationEnd M (x i))).ker ≪≫ₗ
    piEndKernelChart (fun i => tensorRelationEnd M (x i))

/-- **Finite tensor-kernel chart retains actual component classes.**

Let R be commutative, I finite, M,P_i,N_i be R-modules and A_i:P_i→_R N_i. Put J_i=range(1_M⊗(range
A_i).subtype), Q_i=(M⊗_R N_i)/J_i and Q_Π=(M⊗_RΠ_i N_i)/range(1_M⊗(range A_Π).subtype). The index,
ring and module carrier universes are independent. Fix x_i∈relationEndPairs(A_i), q∈ker T_Π and i∈I.

The underlying i-th class of κ_{M,Π}(q) is c_{M,Π}(q)_i in Q_i.

Source: derived here.
-/
@[simp]
theorem finitePiTensorKernelChart_apply (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i))
    (q : (tensorRelationEnd M (piRelationPair A x)).ker) (i : I) :
    (finitePiTensorKernelChart (M := M) A x q i :
      (M ⊗[R] N i) ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A i))) =
      finitePiTensorQuotientChart M A q i := by
  simp only [finitePiTensorKernelChart, LinearEquiv.trans_apply, piEndKernelChart,
    Submodule.coe_ofEq_apply, LinearEquiv.ofSubmodule'_apply]

end MathlibExt.PiRelationCoefficient

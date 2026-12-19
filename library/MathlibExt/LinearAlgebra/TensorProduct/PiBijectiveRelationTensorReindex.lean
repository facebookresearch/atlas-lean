/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiBijectiveRelationReindex
public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiRelationTensorKernels

/-!
# Actual tensor quotient transport of a bijective index change

The original relation quotient isomorphism can be tensored over a commutative
ring. Native tensor quotient equivalences retain the original coefficient-range
models. This tensors an already earned isomorphism and does not interchange a
tensor product with an infinite product.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI uK vM vP vN

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK}
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Original tensor coefficient quotients under bijective index transport.**
Let \(R\) be commutative, \(e:K\simeq I\), \(M,P_i,N_i\) be \(R\)-modules,
and \(A_i:P_i\to_R N_i\). Put
\(Q_I=(M\otimes_R\prod_iN_i)/\operatorname{range}
(1_M\otimes(\operatorname{range} A_\Pi).\mathrm{subtype})\), with the analogous
reindexed original quotient \(Q_K\). Tensoring the earned quotient isomorphism
and using native tensor quotient equivalences gives \(Q_I\simeq_R Q_K\).

Source: derived here.
-/
def piReindexTensorQuotientIso (e : K ≃ I) (A : ∀ i, P i →ₗ[R] N i) :
    ((M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) ≃ₗ[R]
    ((M ⊗[R] (∀ k, N (e k))) ⧸ TensorCoefficientQuotient.coefficientRange M
      (LinearMap.range (LinearMap.piMap (fun k => A (e k))))) :=
  (TensorProduct.tensorQuotientEquiv M (LinearMap.range (LinearMap.piMap A))).symm ≪≫ₗ
    (piReindexRelationQuotientIso e A).lTensor M ≪≫ₗ
    TensorProduct.tensorQuotientEquiv M
      (LinearMap.range (LinearMap.piMap (fun k => A (e k))))

/-- **Actual tensor reindexing retains the original pure tensor class.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\).

For \(e,A,M,Q_I,Q_K\) as above, \(m\in M\) and \(n\in\prod_iN_i\),
the original tensor isomorphism satisfies
\(\rho_{M,e}([m\otimes n])=[m\otimes\rho_e^N(n)]\).

Source: derived here.
-/
@[simp]
theorem piReindexTensorQuotientIso_mk_tmul (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (m : M) (n : ∀ i, N i) :
    piReindexTensorQuotientIso (M := M) e A (Submodule.Quotient.mk (m ⊗ₜ[R] n)) =
      Submodule.Quotient.mk (m ⊗ₜ[R] originalPiReindex (R := R) N e n) := by
  simp only [piReindexTensorQuotientIso, LinearEquiv.trans_apply,
    TensorProduct.tensorQuotientEquiv_symm_apply_tmul_mk, LinearEquiv.lTensor_tmul,
    piReindexRelationQuotientIso_mk, TensorProduct.tensorQuotientEquiv_apply_mk_tmul]

/-- **Finite tensor product charts retain the actual bijective index map.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\).

Assume \(I,K\) finite and use the original presentations and \(e:K\simeq I\).
Let \(c_{M,I},c_{M,K}\) be the earned finite tensor/Pi quotient charts.
Then \(c_{M,K}(\rho_{M,e}(q))_k=c_{M,I}(q)_{e(k)}\) on the original quotients.

Source: derived here.
-/
theorem piReindexTensorQuotientIso_finite_chart [Finite I] [Finite K]
    (e : K ≃ I) (A : ∀ i, P i →ₗ[R] N i) :
    (finitePiTensorQuotientChart M (fun k => A (e k))).toLinearMap.comp
        (piReindexTensorQuotientIso (M := M) e A).toLinearMap =
      (originalPiReindex (R := R)
        (fun i => (M ⊗[R] N i) ⧸
          TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A i))) e).toLinearMap.comp
        (finitePiTensorQuotientChart M A).toLinearMap := by
  let J := TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))
  let F := (finitePiTensorQuotientChart M (fun k => A (e k))).toLinearMap.comp
    (piReindexTensorQuotientIso (M := M) e A).toLinearMap
  let G := (originalPiReindex (R := R)
    (fun i => (M ⊗[R] N i) ⧸ TensorCoefficientQuotient.coefficientRange M
      (LinearMap.range (A i))) e).toLinearMap.comp
        (finitePiTensorQuotientChart M A).toLinearMap
  have h : F.comp J.mkQ = G.comp J.mkQ := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro n
    funext k
    simp only [F, G, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.mkQ_apply, piReindexTensorQuotientIso_mk_tmul,
      finitePiTensorQuotientChart_mk_tmul, originalPiReindex_apply]
  apply LinearMap.ext
  intro q
  obtain ⟨t, rfl⟩ := J.mkQ_surjective q
  exact LinearMap.congr_fun h t

end MathlibExt.PiRelationReindex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorNaturality

/-!
# Actual tensor-action kernels under bijective factor transport

Original coefficient End maps commute with the native dependent-Pi bijection.
Their actual tensor quotient actions therefore commute with the earned tensor
transport. Native submodule restriction retains the original tensor kernels.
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

/-- **Original coefficient End square of the native index bijection.**
**Local data.** Let \(R\) be commutative, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\),
\(x_i\in\operatorname{relationEndPairs}(A_i)\), and \(e:K\simeq I\).

Let \(A_i:P_i\to_R N_i\), \(x_i=(b_i,d_i)\in\operatorname{relationEndPairs}(A_i)\)
and \(e:K\simeq I\). The original coefficient maps satisfy
\(\rho_e^N b_{\Phi(x)}=b_{\Phi(x\circ e)}\rho_e^N\).

Source: derived here.
-/
theorem originalPiReindex_coefficient_square (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (originalPiReindex (R := R) N e).toLinearMap.comp (coefficientEnd (piRelationPair A x)) =
      (coefficientEnd (piRelationPair (fun k => A (e k)) (fun k => x (e k)))).comp
        (originalPiReindex (R := R) N e).toLinearMap := by
  apply LinearMap.ext
  intro n
  funext k
  rfl

/-- **Actual tensor quotient actions commute with bijective reindexing.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\).

For the original paired actions and \(e\), fix an \(R\)-module \(M\).
Let \(T_I=\operatorname{tensorRelationEnd}(M,\Phi(x))\) on
\(Q_I=(M\otimes_R\prod_iN_i)/J_I\), where
\(J_I=\operatorname{range}(1_M\otimes(\operatorname{range} A_\Pi).\mathrm{subtype})\).
With the analogous reindexed \(T_K,Q_K\), one has \(\rho_{M,e}T_I=T_K\rho_{M,e}\).

Source: derived here.
-/
theorem piReindexTensorQuotientIso_action (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (piReindexTensorQuotientIso (M := M) e A).toLinearMap.comp
        (tensorRelationEnd M (piRelationPair A x)) =
      (tensorRelationEnd M (piRelationPair (fun k => A (e k)) (fun k => x (e k)))).comp
        (piReindexTensorQuotientIso (M := M) e A).toLinearMap := by
  let F := (piReindexTensorQuotientIso (M := M) e A).toLinearMap.comp
    (tensorRelationEnd M (piRelationPair A x))
  let G := (tensorRelationEnd M
    (piRelationPair (fun k => A (e k)) (fun k => x (e k)))).comp
      (piReindexTensorQuotientIso (M := M) e A).toLinearMap
  let J := TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))
  have hFG : F.comp J.mkQ = G.comp J.mkQ := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro n
    have hcoef := LinearMap.congr_fun (originalPiReindex_coefficient_square e A x) n
    simp only [F, G, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.mkQ_apply, tensorRelationEnd_mk, LinearMap.lTensor_tmul,
      piReindexTensorQuotientIso_mk_tmul, hcoef]
  apply LinearMap.ext
  intro q
  obtain ⟨t, rfl⟩ := J.mkQ_surjective q
  exact LinearMap.congr_fun hFG t

/-- **Exact original tensor-kernel image under bijective reindexing.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\). For paired actions \(x_i\), put \(T_I=\operatorname{tensorRelationEnd}(M,\Phi(x))\) and
let \(T_K\) be its reindexed action.

For \(T_I,T_K,Q_I,Q_K\) and the earned tensor quotient isomorphism \(c=\rho_{M,e}\)
above, the actual kernels satisfy \((\ker T_I).\mathrm{map}(c)=\ker T_K\).
The inverse-image direction uses the actual native inverse of \(c\).

Source: derived here.
-/
theorem piReindexTensorKernel_image (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (tensorRelationEnd M (piRelationPair A x)).ker.map
        (piReindexTensorQuotientIso (M := M) e A).toLinearMap =
      (tensorRelationEnd M
        (piRelationPair (fun k => A (e k)) (fun k => x (e k)))).ker := by
  apply Submodule.ext
  intro q
  constructor
  · rintro ⟨z, hz, rfl⟩
    change tensorRelationEnd M (piRelationPair A x) z = 0 at hz
    change tensorRelationEnd M (piRelationPair (fun k => A (e k)) (fun k => x (e k)))
      (piReindexTensorQuotientIso (M := M) e A z) = 0
    have h := LinearMap.congr_fun (piReindexTensorQuotientIso_action (M := M) e A x) z
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hz, map_zero] using h.symm
  · intro hq
    let c := piReindexTensorQuotientIso (M := M) e A
    let z := c.symm q
    have hz : tensorRelationEnd M (piRelationPair A x) z = 0 := by
      apply c.injective
      have h := LinearMap.congr_fun (piReindexTensorQuotientIso_action (M := M) e A x) z
      change tensorRelationEnd M
        (piRelationPair (fun k => A (e k)) (fun k => x (e k))) q = 0 at hq
      calc
        c (tensorRelationEnd M (piRelationPair A x) z) =
            tensorRelationEnd M (piRelationPair (fun k => A (e k))
              (fun k => x (e k))) (c z) := h
        _ = 0 := by
          dsimp only [z]
          rw [LinearEquiv.apply_symm_apply, hq]
        _ = c 0 := (map_zero c).symm
    exact ⟨z, hz, c.apply_symm_apply q⟩

/-- **Earned original tensor-kernel isomorphism under index transport.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\). For paired actions \(x_i\), put \(T_I=\operatorname{tensorRelationEnd}(M,\Phi(x))\) and
let \(T_K\) be its reindexed action.

For the same presentations, paired actions and \(e:K\simeq I\), native
submodule restriction of \(\rho_{M,e}\) gives \(\ker T_I\simeq_R\ker T_K\).
This statement concerns the actual original coefficient-range quotients.

Source: derived here.
-/
def piReindexTensorKernelIso (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (tensorRelationEnd M (piRelationPair A x)).ker ≃ₗ[R]
      (tensorRelationEnd M (piRelationPair (fun k => A (e k)) (fun k => x (e k)))).ker :=
  (piReindexTensorQuotientIso (M := M) e A).ofSubmodules _ _
    (piReindexTensorKernel_image (M := M) e A x)

/-- **Original tensor-kernel transport retains the quotient class.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\). For paired actions \(x_i\), put \(T_I=\operatorname{tensorRelationEnd}(M,\Phi(x))\) and
let \(T_K\) be its reindexed action.

For \(q\in\ker T_I\), the underlying original quotient class of the transported
kernel element is \(\rho_{M,e}(q)\) in \(Q_K\).

Source: derived here.
-/
@[simp]
theorem piReindexTensorKernelIso_value (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i))
    (q : (tensorRelationEnd M (piRelationPair A x)).ker) :
    (piReindexTensorKernelIso (M := M) e A x q :
      (M ⊗[R] (∀ k, N (e k))) ⧸ TensorCoefficientQuotient.coefficientRange M
        (LinearMap.range (LinearMap.piMap (fun k => A (e k))))) =
      piReindexTensorQuotientIso (M := M) e A q := by
  exact LinearEquiv.ofSubmodules_apply _ _ _

/-- **Composition of actual tensor-kernel reindexings.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\). For paired actions \(x_i\), put \(T_I=\operatorname{tensorRelationEnd}(M,\Phi(x))\) and
let \(T_K\) be its reindexed action.

Let \(e:K\simeq I\), \(f:H\simeq K\), an \(R\)-module \(M\), original
presentations \(A_i\), and paired actions \(x_i\) be given. Their earned maps on
the actual tensor quotient kernels satisfy \(\kappa_{M,e};\kappa_{M,f}
=\kappa_{M,f;e}\). All quotient and kernel objects remain the original ones.

Source: derived here.
-/
theorem piReindexTensorKernelIso_trans {H : Type*} (e : K ≃ I) (f : H ≃ K)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (piReindexTensorKernelIso (M := M) e A x).trans
        (piReindexTensorKernelIso (M := M) f (fun k => A (e k)) (fun k => x (e k))) =
      piReindexTensorKernelIso (M := M) (f.trans e) A x := by
  apply LinearEquiv.ext
  intro q
  apply Subtype.ext
  simp only [LinearEquiv.trans_apply, piReindexTensorKernelIso_value]
  simpa only [LinearEquiv.trans_apply] using
    congrArg (fun c => c (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))))
      (piReindexTensorQuotientIso_trans (M := M) e f A)

/-- **Original ordinary tensor-action power kernels under bijective transport.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\). For paired actions \(x_i\), put \(T_I=\operatorname{tensorRelationEnd}(M,\Phi(x))\) and
let \(T_K\) be its reindexed action.

For \(e:K\simeq I\), \(A_i\), \(x_i\), an \(R\)-module \(M\), and
\(n\in\mathbb N\), the actual tensor actions obey
\(\ker(T_I^n)\simeq_R\ker(T_K^n)\). This uses ordinary relation-pair powers
and the native tensor action ring map; no nilpotence or flatness is assumed.

Source: derived here.
-/
def piReindexTensorPowerKernelIso (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) (n : ℕ) :
    ((tensorRelationEnd M (piRelationPair A x)) ^ n).ker ≃ₗ[R]
      ((tensorRelationEnd M
        (piRelationPair (fun k => A (e k)) (fun k => x (e k)))) ^ n).ker := by
  simpa only [piRelationPair_pow, tensorRelationEnd_pow] using
    piReindexTensorKernelIso (M := M) e A (fun i => x i ^ n)

end MathlibExt.PiRelationReindex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiBijectiveRelationKernelReindex

/-!
# Coherence of original bijective relation reindexing

Identity and composed bijections give the corresponding original quotient
maps. The actual inverse retains original representatives, and the earned
kernel restriction inherits composition from those same quotient maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI uK uH vP vN

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI} {K : Type uK} {H : Type uH}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Identity reindexing retains the original dependent product.**
For a ring \(R\), an index type \(I\), and \(R\)-modules \(N_i\),
\(\rho_{\mathrm{id}}=\mathrm{id}_{\prod_iN_i}\) as native linear equivalences.

Source: derived here.
-/
@[simp]
theorem originalPiReindex_refl :
    originalPiReindex (R := R) N (Equiv.refl I) = LinearEquiv.refl R (∀ i, N i) := by
  apply LinearEquiv.ext
  intro n
  funext i
  rfl

/-- **Composition of original dependent-Pi reindexing.**
**Local data.** Let \(R\) be a ring, \(N_i\) be \(R\)-modules, and \(e:K\simeq I\), \(f:H\simeq K\)
be actual bijections.

Let \(e:K\simeq I\), \(f:H\simeq K\), and \(N_i\) be \(R\)-modules.
Then \(\rho_e;\rho_f=\rho_{f;e}\), where the intermediate family is
\(N_{e(k)}\) and the final family is \(N_{e(f(h))}\).

Source: derived here.
-/
theorem originalPiReindex_trans (e : K ≃ I) (f : H ≃ K) :
    (originalPiReindex (R := R) N e).trans
        (originalPiReindex (R := R) (fun k => N (e k)) f) =
      originalPiReindex (R := R) N (f.trans e) := by
  apply LinearEquiv.ext
  intro n
  funext h
  rfl

/-- **Identity bijection retains the original relation quotient.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient.

For \(A_i:P_i\to_R N_i\) over a ring \(R\), put
\(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\).
The earned map \(\bar\rho_{\mathrm{id}}\) equals the native identity on \(C_I\).

Source: derived here.
-/
@[simp]
theorem piReindexRelationQuotientIso_refl (A : ∀ i, P i →ₗ[R] N i) :
    piReindexRelationQuotientIso (Equiv.refl I) A =
      LinearEquiv.refl R ((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) := by
  apply LinearEquiv.ext
  intro q
  obtain ⟨n, rfl⟩ := (LinearMap.range (LinearMap.piMap A)).mkQ_surjective q
  simp only [piReindexRelationQuotientIso_mk, originalPiReindex_refl] <;> rfl

/-- **Composition of earned original quotient reindexings.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient.

For original presentations \(A_i:P_i\to_R N_i\), bijections \(e:K\simeq I\)
and \(f:H\simeq K\), one has
\(\bar\rho_e;\bar\rho_f=\bar\rho_{f;e}\) on the actual original quotients.

Source: derived here.
-/
theorem piReindexRelationQuotientIso_trans (e : K ≃ I) (f : H ≃ K)
    (A : ∀ i, P i →ₗ[R] N i) :
    (piReindexRelationQuotientIso e A).trans
        (piReindexRelationQuotientIso f (fun k => A (e k))) =
      piReindexRelationQuotientIso (f.trans e) A := by
  apply LinearEquiv.ext
  intro q
  obtain ⟨n, rfl⟩ := (LinearMap.range (LinearMap.piMap A)).mkQ_surjective q
  simp only [LinearEquiv.trans_apply, piReindexRelationQuotientIso_mk] <;> rfl

/-- **Actual inverse quotient transport retains an original representative.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient.

Let \(e:K\simeq I\), \(A_i:P_i\to_R N_i\), and
\(n\in\prod_kN_{e(k)}\). On the original reindexed quotient,
\(\bar\rho_e^{-1}([n])=[(\rho_e^N)^{-1}(n)]\).

Source: derived here.
-/
@[simp]
theorem piReindexRelationQuotientIso_symm_mk (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (n : ∀ k, N (e k)) :
    (piReindexRelationQuotientIso e A).symm (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ((originalPiReindex (R := R) N e).symm n) := by
  apply (piReindexRelationQuotientIso e A).injective
  simp only [LinearEquiv.apply_symm_apply, piReindexRelationQuotientIso_mk,
    LinearEquiv.apply_symm_apply]

/-- **Composition of actual quotient-action kernel transports.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient. For paired actions \(x_i\), put
\(b_I=\operatorname{relationQuotientEnd}(\Phi(x))\) and let \(b_K\) be its reindexed action.

Let \(x_i\in\operatorname{relationEndPairs}(A_i)\), \(e:K\simeq I\), and
\(f:H\simeq K\). The earned transports of the actual coupled quotient kernels
satisfy \(\kappa_e;\kappa_f=\kappa_{f;e}\), retaining the same original classes.

Source: derived here.
-/
theorem piReindexRelationKernelIso_trans (e : K ≃ I) (f : H ≃ K)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (piReindexRelationKernelIso e A x).trans
        (piReindexRelationKernelIso f (fun k => A (e k)) (fun k => x (e k))) =
      piReindexRelationKernelIso (f.trans e) A x := by
  apply LinearEquiv.ext
  intro q
  apply Subtype.ext
  simp only [LinearEquiv.trans_apply, piReindexRelationKernelIso_value]
  simpa only [LinearEquiv.trans_apply] using
    congrArg (fun c => c (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)))
      (piReindexRelationQuotientIso_trans e f A)

end MathlibExt.PiRelationReindex

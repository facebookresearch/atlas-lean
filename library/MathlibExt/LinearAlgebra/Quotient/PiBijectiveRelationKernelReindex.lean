/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiBijectiveRelationReindex
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Original coupled quotient kernels under bijective index transport

The original quotient-action square identifies the image of the actual source
kernel with the actual reindexed kernel. Native submodule restriction therefore
gives their linear equivalence and retains every original quotient class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI uK vP vN

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI} {K : Type uK}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Exact image of the original quotient-action kernel under index transport.**
Let \(R\) be a ring, \(e:K\simeq I\), \(A_i:P_i\to_R N_i\) be maps of
\(R\)-modules and \(x_i\in\operatorname{relationEndPairs}(A_i)\).
Put \(b_I=\operatorname{relationQuotientEnd}(\Phi(x))\), with the analogous
reindexed \(b_K\), and \(c=\operatorname{piReindexRelationQuotientIso}(e,A)\).
Then \((\ker b_I).\mathrm{map}(c)=\ker b_K\), using the actual quotient
action square and the native inverse of \(c\).

Source: derived here.
-/
theorem piReindexRelationKernel_image (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (relationQuotientEnd (piRelationPair A x)).ker.map
        (piReindexRelationQuotientIso e A).toLinearMap =
      (relationQuotientEnd (piRelationPair (fun k => A (e k)) (fun k => x (e k)))).ker := by
  apply Submodule.ext
  intro q
  constructor
  · rintro ⟨z, hz, rfl⟩
    change relationQuotientEnd (piRelationPair A x) z = 0 at hz
    change relationQuotientEnd (piRelationPair (fun k => A (e k)) (fun k => x (e k)))
      (piReindexRelationQuotientIso e A z) = 0
    have h := LinearMap.congr_fun (piReindexRelationQuotientIso_action e A x) z
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hz, map_zero] using h.symm
  · intro hq
    let c := piReindexRelationQuotientIso e A
    let z := c.symm q
    have hz : relationQuotientEnd (piRelationPair A x) z = 0 := by
      apply c.injective
      have h := LinearMap.congr_fun (piReindexRelationQuotientIso_action e A x) z
      change relationQuotientEnd
        (piRelationPair (fun k => A (e k)) (fun k => x (e k))) q = 0 at hq
      calc
        c (relationQuotientEnd (piRelationPair A x) z) =
            relationQuotientEnd (piRelationPair (fun k => A (e k))
              (fun k => x (e k))) (c z) := h
        _ = 0 := by
          dsimp only [z]
          rw [LinearEquiv.apply_symm_apply, hq]
        _ = c 0 := (map_zero c).symm
    exact ⟨z, hz, c.apply_symm_apply q⟩

/-- **Earned equivalence of the original reindexed quotient kernels.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient. For paired actions \(x_i\), put
\(b_I=\operatorname{relationQuotientEnd}(\Phi(x))\) and let \(b_K\) be its reindexed action.

For \(e,A,x,b_I,b_K,c\) as above, the exact kernel-image equality gives
\(\ker b_I\simeq_R\ker b_K\) through the native submodule restriction of
the already earned original quotient isomorphism \(c\).

Source: derived here.
-/
def piReindexRelationKernelIso (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (relationQuotientEnd (piRelationPair A x)).ker ≃ₗ[R]
      (relationQuotientEnd (piRelationPair (fun k => A (e k)) (fun k => x (e k)))).ker :=
  (piReindexRelationQuotientIso e A).ofSubmodules _ _
    (piReindexRelationKernel_image e A x)

/-- **Kernel transport retains its original quotient class.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient. For paired actions \(x_i\), put
\(b_I=\operatorname{relationQuotientEnd}(\Phi(x))\) and let \(b_K\) be its reindexed action.

For \(q\in\ker b_I\), the underlying quotient class of the transported
kernel element is \(c(q)\) in the original reindexed quotient.

Source: derived here.
-/
@[simp]
theorem piReindexRelationKernelIso_value (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i))
    (q : (relationQuotientEnd (piRelationPair A x)).ker) :
    (piReindexRelationKernelIso e A x q :
      (∀ k, N (e k)) ⧸ LinearMap.range (LinearMap.piMap (fun k => A (e k)))) =
      piReindexRelationQuotientIso e A q := by
  exact LinearEquiv.ofSubmodules_apply _ _ _

/-- **Original ordinary-power kernels are preserved by bijective reindexing.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient. For paired actions \(x_i\), put
\(b_I=\operatorname{relationQuotientEnd}(\Phi(x))\) and let \(b_K\) be its reindexed action.

For the same ring, modules, original paired actions and \(e:K\simeq I\),
fix \(n\in\mathbb N\). Actual relation-pair and quotient End powers give
\(\ker(b_I^n)\simeq_R\ker(b_K^n)\), without a nilpotence or flatness input.

Source: derived here.
-/
def piReindexRelationPowerKernelIso (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) (n : ℕ) :
    ((relationQuotientEnd (piRelationPair A x)) ^ n).ker ≃ₗ[R]
      ((relationQuotientEnd
        (piRelationPair (fun k => A (e k)) (fun k => x (e k)))) ^ n).ker := by
  simpa only [piRelationPair_pow, relationQuotientEnd_pow] using
    piReindexRelationKernelIso e A (fun i => x i ^ n)

end MathlibExt.PiRelationReindex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorKernelTransport

/-!
# Actual tensor-kernel presentation maps commute with bijective reindexing

The canonical presentation-kernel restrictions retain their original quotient
classes. The already proved tensor presentation square therefore transports
them through the actual earned kernel isomorphism, without flatness input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI uK vM vP vQ vN vL

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient ProductRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK}
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **Actual tensor-kernel maps are natural in bijective factor transport.**
**Local data.** Let \(R\) be commutative, \(e:K\simeq I\), \(A_i:P_i\to_R N_i\), \(B_i:Q_i\to_R
L_i\), and \(g_i A_i=B_i f_i\). All displayed maps use those original presentations. Fix an
\(R\)-module \(M\); the tensor quotients are by \(\operatorname{range}(1_M\otimes
(\operatorname{range} A_\Pi).\mathrm{subtype})\). Let \(x_i,y_i\) be the original paired actions and
assume \(g_i b_{x_i}=b_{y_i}g_i\).

Let \(e:K\simeq I\), \(A_i:P_i\to_R N_i\), \(B_i:Q_i\to_R L_i\),
\(g_i A_i=B_i f_i\), \(x_i\in\operatorname{relationEndPairs}(A_i)\), and
\(y_i\in\operatorname{relationEndPairs}(B_i)\). Assume the actual coefficient
square \(g_i b_{x_i}=b_{y_i}g_i\), and fix an \(R\)-module \(M\).
With canonical original and reindexed tensor-kernel maps \(K_{M,g,I},K_{M,g,K}\),
the earned isomorphisms satisfy \(\kappa_{M,e}^B K_{M,g,I}
=K_{M,g,K}\kappa_{M,e}^A\).

Source: derived here.
-/
theorem piReindexTensorKernelIso_naturality (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i)) :
    (piReindexTensorKernelIso (M := M) e B y).toLinearMap.comp
      (tensorPresentationCoefficientKernelMap (M := M)
        (LinearMap.piMap A) (LinearMap.piMap B) (LinearMap.piMap f) (LinearMap.piMap g)
        (piPresentation_square A B f g h) (piRelationPair A x) (piRelationPair B y)
        (piCoefficient_square A B g x y hg)) =
    (tensorPresentationCoefficientKernelMap (M := M)
      (LinearMap.piMap (fun k => A (e k))) (LinearMap.piMap (fun k => B (e k)))
      (LinearMap.piMap (fun k => f (e k))) (LinearMap.piMap (fun k => g (e k)))
      (piPresentation_square (fun k => A (e k)) (fun k => B (e k))
        (fun k => f (e k)) (fun k => g (e k)) (fun k => h (e k)))
      (piRelationPair (fun k => A (e k)) (fun k => x (e k)))
      (piRelationPair (fun k => B (e k)) (fun k => y (e k)))
      (piCoefficient_square (fun k => A (e k)) (fun k => B (e k))
        (fun k => g (e k)) (fun k => x (e k)) (fun k => y (e k))
        (fun k => hg (e k)))).comp (piReindexTensorKernelIso (M := M) e A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piReindexTensorKernelIso_value]
  change piReindexTensorQuotientIso (M := M) e B
      (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h) q) =
    tensorPresentationMap M (LinearMap.piMap (fun k => A (e k)))
      (LinearMap.piMap (fun k => B (e k)))
      (LinearMap.piMap (fun k => f (e k))) (LinearMap.piMap (fun k => g (e k)))
      (piPresentation_square (fun k => A (e k)) (fun k => B (e k))
        (fun k => f (e k)) (fun k => g (e k)) (fun k => h (e k)))
      (piReindexTensorQuotientIso (M := M) e A q)
  exact LinearMap.congr_fun (piReindexTensorQuotientIso_naturality (M := M) e A B f g h) q

end MathlibExt.PiRelationReindex

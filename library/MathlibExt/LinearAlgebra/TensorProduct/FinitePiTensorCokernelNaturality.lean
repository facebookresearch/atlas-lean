/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiTensorCoefficientRangeCokernel
public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiRelationTensorNaturality

/-!
# Actual finite tensorized operator cokernel naturality

Original presentation and coefficient squares preserve the actual tensorized
operator range. Native mapQ gives its actual cokernel map, and the earned finite
component chart retains all original component presentation maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI vM vP vQ vN vL

namespace MathlibExt.PiRelationRange

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} [Finite I]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **Original finite tensor presentation map preserves the actual operator image.**
Let \(A_i:P_i\to_R N_i\), \(B_i:Q_i\to_R L_i\), \(g_i A_i=B_i f_i\),
and paired actions \(x_i,y_i\) satisfy \(g_i b_{x_i}=b_{y_i}g_i\).
For the actual indexed tensorPresentationMap \(u\), the original tensor actions
satisfy \(\operatorname{range}T_A\le u^{-1}(\operatorname{range}T_B)\).
Only the earned operator square is used, with no flatness assumption on \(M\).

Source: derived here.
-/
private theorem finiteTensorOperatorRange_preserved
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i)) :
    LinearMap.range (tensorRelationEnd M (piRelationPair A x)) ≤
      (LinearMap.range (tensorRelationEnd M (piRelationPair B y))).comap
        (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
          (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)) := by
  rintro q ⟨z, rfl⟩
  let u := tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
    (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)
  refine ⟨u z, ?_⟩
  exact (LinearMap.congr_fun
    (tensorPresentationMap_action (M := M) (LinearMap.piMap A) (LinearMap.piMap B)
      (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)
      (piRelationPair A x) (piRelationPair B y) (piCoefficient_square A B g x y hg)) z).symm

/-- **Actual indexed tensorized operator cokernel map.**
For the same original finite data, \(u\) is the actual indexed tensorPresentationMap,
\(T_A,T_B\) the original tensorized paired actions, and \(Q_A,Q_B\) their original
coefficient-range quotients. Native mapQ defines
\(Q_A/\operatorname{range}T_A\to_R Q_B/\operatorname{range}T_B\),
with the original representative \([q]\mapsto[u(q)]\).

Source: derived here.
-/
def finitePiTensorCoefficientCokernelMap
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i)) :
    (((M ⊗[R] (∀ i, N i)) ⧸ TensorCoefficientQuotient.coefficientRange M
      (LinearMap.range (LinearMap.piMap A))) ⧸
      LinearMap.range (tensorRelationEnd M (piRelationPair A x))) →ₗ[R]
    (((M ⊗[R] (∀ i, L i)) ⧸ TensorCoefficientQuotient.coefficientRange M
      (LinearMap.range (LinearMap.piMap B))) ⧸
      LinearMap.range (tensorRelationEnd M (piRelationPair B y))) :=
  (LinearMap.range (tensorRelationEnd M (piRelationPair A x))).mapQ
    (LinearMap.range (tensorRelationEnd M (piRelationPair B y)))
    (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
      (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h))
    (finiteTensorOperatorRange_preserved (M := M) A B f g h x y hg)

/-- **Actual finite tensorized cokernel map retains its original class.**
For \(q\in Q_A\) and the original \(u\), the map sends
\([q]\) to \([u(q)]\) modulo the actual target \(\operatorname{range}T_B\).

Source: derived here.
-/
@[simp]
theorem finitePiTensorCoefficientCokernelMap_mk
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i))
    (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) :
    finitePiTensorCoefficientCokernelMap (M := M) A B f g h x y hg (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h) q) := rfl

/-- **Actual finite tensorized cokernel charts retain component presentation maps.**
For the original finite data, \(q\in Q_A\) and \(i\in I\), the target component
of the cokernel map is \([T_{g_i}(c_{M,A}(q)_i)]\), modulo the actual
\(\operatorname{range}T_{y_i}\). The maps \(T_{g_i}\) are the original
component tensorPresentationMap constructions.

Source: derived here.
-/
theorem finitePiTensorCoefficientCokernelChart_naturality_mk
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i))
    (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) (i : I) :
    finitePiTensorCoefficientCokernelChart (M := M) B y
      (finitePiTensorCoefficientCokernelMap (M := M) A B f g h x y hg
        (Submodule.Quotient.mk q)) i =
    Submodule.Quotient.mk (tensorPresentationMap M (A i) (B i) (f i) (g i) (h i)
      (finitePiTensorQuotientChart M A q i)) := by
  simp only [finitePiTensorCoefficientCokernelMap_mk, finitePiTensorCoefficientCokernelChart_mk]
  apply congrArg Submodule.Quotient.mk
  exact congrFun (LinearMap.congr_fun
    (finitePiTensorQuotientChart_naturality (M := M) A B f g h) q) i

end MathlibExt.PiRelationRange

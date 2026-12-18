/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationIndexRestriction

/-!
# Actual indexed quotient and finite tensor composition

The original induced quotient and tensor quotient coordinate restrictions compose with their actual index maps. No monicity, exactness, or infinite tensor interchange assertion is added.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI uK uH vM vP vN

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {I : Type uI} {K : Type uK} {H : Type uH}
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Original indexed quotient restrictions compose on their actual classes.**

Let R be commutative, A_i:P_i→_R N_i be an indexed family, r:K→I and s:H→K. The actual coordinate
restrictions have induced original quotient maps q_r,q_s,q_{r∘s}; their presentations and component
universes are retained.

q_s∘q_r=q_{r∘s}. Both maps are the original presentationQuotientMap constructions, not maps on a
replacement product model.

Source: derived here.
-/
theorem piRelationIndexMap_comp (r : K → I) (s : H → K)
    (A : ∀ i, P i →ₗ[R] N i) :
    (piRelationIndexMap s (fun k => A (r k))).comp (piRelationIndexMap r A) =
      piRelationIndexMap (r ∘ s) A := by
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := (LinearMap.range (LinearMap.piMap A)).mkQ_surjective q
  simp only [piRelationIndexMap, LinearMap.comp_apply, presentationQuotientMap_mk]
  rfl

/-- **Actual finite tensor quotient restrictions compose.**

Let R be commutative, A_i:P_i→_R N_i be an indexed family, r:K→I and s:H→K. The actual coordinate
restrictions have induced original quotient maps q_r,q_s,q_{r∘s}; their presentations and component
universes are retained. Assume I,K,H finite and fix an R-module M; T_{q_r} denotes the actual
tensorPresentationMap on the coefficient-range quotient.

T_{q_s}∘T_{q_r}=T_{q_{r∘s}}, as original maps on the original finite tensor quotients.

Source: derived here.
-/
theorem finitePiTensorIndexMap_comp [Finite I] [Finite K] [Finite H]
    (r : K → I) (s : H → K) (A : ∀ i, P i →ₗ[R] N i) :
    (finitePiTensorIndexMap (M := M) s (fun k => A (r k))).comp
      (finitePiTensorIndexMap (M := M) r A) =
        finitePiTensorIndexMap (M := M) (r ∘ s) A := by
  let F := (finitePiTensorIndexMap (M := M) s (fun k => A (r k))).comp
    (finitePiTensorIndexMap (M := M) r A)
  let G := finitePiTensorIndexMap (M := M) (r ∘ s) A
  let J := MathlibExt.TensorCoefficientQuotient.coefficientRange M
    (LinearMap.range (LinearMap.piMap A))
  have h : F.comp J.mkQ = G.comp J.mkQ := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro n
    simp only [F, G, LinearMap.comp_apply, Submodule.mkQ_apply,
      finitePiTensorIndexMap_mk_tmul, Function.comp_apply]
  apply LinearMap.ext
  intro q
  obtain ⟨t, rfl⟩ := J.mkQ_surjective q
  exact LinearMap.congr_fun h t

end MathlibExt.PiRelationCoefficient

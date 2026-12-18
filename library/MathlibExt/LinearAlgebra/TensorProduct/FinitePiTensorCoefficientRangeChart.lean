/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiTensorCoefficientRangeCokernel

/-!
# Earned finite tensorized coefficient range charts

The actual finite tensor quotient component chart restricts to the original
tensorized operator range. Its original range-image equality supplies actual
component range witnesses, injectivity and surjectivity; native ofBijective
then gives the range equivalence without a flatness input.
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

/-- **Actual finite tensor range coordinates retain component range witnesses.**
For original \(A_i:P_i\to_R N_i\), paired \(x_i\), finite \(I\), and an
\(R\)-module \(M\), let \(c_M\) be the earned finite tensor quotient chart,
\(T_\Pi\) the actual indexed tensorized action, and \(T_i\) its component actions.
For \(q\in\operatorname{range}T_\Pi\), the component \(c_M(q)_i\) lies in
the actual \(\operatorname{range}T_i\).

Source: derived here.
-/
private theorem finiteTensorRangeComponent_mem (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i))
    (q : LinearMap.range (tensorRelationEnd M (piRelationPair A x))) (i : I) :
    finitePiTensorQuotientChart M A q i ∈ LinearMap.range (tensorRelationEnd M (x i)) := by
  have h : finitePiTensorQuotientChart M A q ∈
      LinearMap.range (LinearMap.piMap (fun i => tensorRelationEnd M (x i))) :=
    (finitePiTensorCoefficientRange_image (M := M) A x).le ⟨q, q.property, rfl⟩
  have hp := (piMap_range (fun i => tensorRelationEnd M (x i))).le h
  exact hp i (Set.mem_univ i)

/-- **Original coordinate map on the actual finite tensorized operator range.**
For the same data, the map \(\operatorname{range}T_\Pi\to_R
\prod_i\operatorname{range}T_i\) sends \(q\) to \((c_M(q)_i)_i\),
retaining every original component range witness.

Source: derived here.
-/
def finitePiTensorCoefficientRangeMap (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    LinearMap.range (tensorRelationEnd M (piRelationPair A x)) →ₗ[R]
      ∀ i, LinearMap.range (tensorRelationEnd M (x i)) where
  toFun q i := ⟨finitePiTensorQuotientChart M A q i, finiteTensorRangeComponent_mem A x q i⟩
  map_add' q q' := by
    funext i
    apply Subtype.ext
    exact congrFun ((finitePiTensorQuotientChart M A).map_add q q') i
  map_smul' a q := by
    funext i
    apply Subtype.ext
    exact congrFun ((finitePiTensorQuotientChart M A).map_smul a q) i

/-- **The actual finite tensor range coordinate map is bijective.**
The earned finite tensor quotient chart supplies injectivity, while the actual
range-image equality supplies an original preimage for every component-range family.

Source: derived here.
-/
theorem finitePiTensorCoefficientRangeMap_bijective (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    Function.Bijective (finitePiTensorCoefficientRangeMap (M := M) A x) := by
  classical
  constructor
  · intro q q' h
    apply Subtype.ext
    apply (finitePiTensorQuotientChart M A).injective
    funext i
    exact congrArg Subtype.val (congrFun h i)
  · intro v
    let u := fun i => (v i).val
    have hu : u ∈ Submodule.pi Set.univ
        (fun i => LinearMap.range (tensorRelationEnd M (x i))) := fun i _ => (v i).property
    have hp := (piMap_range (fun i => tensorRelationEnd M (x i))).symm.le hu
    rcases (finitePiTensorCoefficientRange_image (M := M) A x).symm.le hp with ⟨q, hq, he⟩
    refine ⟨⟨q, hq⟩, ?_⟩
    funext i
    apply Subtype.ext
    exact congrFun he i

/-- **Earned original finite tensorized coefficient range chart.**
Native ofBijective on the actual coordinate map gives
\(\operatorname{range}T_\Pi\simeq_R\prod_i\operatorname{range}T_i\).
It compares original operator ranges on original tensor quotient models, with no flatness premise.

Source: derived here.
-/
def finitePiTensorCoefficientRangeChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    LinearMap.range (tensorRelationEnd M (piRelationPair A x)) ≃ₗ[R]
      ∀ i, LinearMap.range (tensorRelationEnd M (x i)) :=
  LinearEquiv.ofBijective (finitePiTensorCoefficientRangeMap (M := M) A x)
    (finitePiTensorCoefficientRangeMap_bijective (M := M) A x)

end MathlibExt.PiRelationRange

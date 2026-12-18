/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientCokernel

/-!
# Actual original indexed coefficient range charts

The original quotient component chart restricts to the actual coupled operator
range. Its coordinate map is injective and surjective by the earned original
range-image equality, giving a native linear equivalence of the actual ranges.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vN

namespace MathlibExt.PiRelationRange

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Original coefficient-range coordinates are actual component range elements.**
For \(A_i:P_i\to_R N_i\), paired \(x_i\), original quotient chart \(c\), and
\(q\in\operatorname{range}b_\Pi\), its component \(c(q)_i\) belongs to
\(\operatorname{range}b_i\). Here \(b_\Pi=\operatorname{relationQuotientEnd}(\Phi(x))\)
and \(b_i=\operatorname{relationQuotientEnd}(x_i)\) are the actual original actions.

Source: derived here.
-/
private theorem originalRangeComponent_mem (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i))
    (q : LinearMap.range (relationQuotientEnd (piRelationPair A x))) (i : I) :
    piRelationQuotientChart A q i ∈ LinearMap.range (relationQuotientEnd (x i)) := by
  have h : piRelationQuotientChart A q ∈
      Submodule.pi Set.univ (fun i => LinearMap.range (relationQuotientEnd (x i))) :=
    (piRelationCoefficientRange_components A x).le ⟨q, q.property, rfl⟩
  exact h i (Set.mem_univ i)

/-- **Actual indexed coordinate map on the original coefficient range.**
For the original \(A_i,x_i,c,b_\Pi,b_i\), the map
\(\operatorname{range}b_\Pi\to_R\prod_i\operatorname{range}b_i\) sends
\(q\) to \((c(q)_i)_i\), with the earned original range witnesses.

Source: derived here.
-/
def piRelationCoefficientRangeMap (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    LinearMap.range (relationQuotientEnd (piRelationPair A x)) →ₗ[R]
      ∀ i, LinearMap.range (relationQuotientEnd (x i)) where
  toFun q i := ⟨piRelationQuotientChart A q i, originalRangeComponent_mem A x q i⟩
  map_add' q q' := by
    funext i
    apply Subtype.ext
    exact congrFun ((piRelationQuotientChart A).map_add q q') i
  map_smul' a q := by
    funext i
    apply Subtype.ext
    exact congrFun ((piRelationQuotientChart A).map_smul a q) i

/-- **The original coefficient-range coordinate map is bijective.**
For the same original data, injectivity follows from the earned quotient chart.
Every actual component-range family lies in its original range image and gives
an original \(\operatorname{range}b_\Pi\) preimage. Thus the coordinate map is bijective.

Source: derived here.
-/
theorem piRelationCoefficientRangeMap_bijective (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    Function.Bijective (piRelationCoefficientRangeMap A x) := by
  classical
  constructor
  · intro q q' h
    apply Subtype.ext
    apply (piRelationQuotientChart A).injective
    funext i
    exact congrArg Subtype.val (congrFun h i)
  · intro v
    let u := fun i => (v i).val
    have hu : u ∈ Submodule.pi Set.univ
        (fun i => LinearMap.range (relationQuotientEnd (x i))) := fun i _ => (v i).property
    rcases (piRelationCoefficientRange_components A x).symm.le hu with ⟨q, hq, he⟩
    refine ⟨⟨q, hq⟩, ?_⟩
    funext i
    apply Subtype.ext
    exact congrFun he i

/-- **Earned original indexed coefficient range chart.**
For the actual original actions, native ofBijective applied to the earned
coordinate map gives \(\operatorname{range}b_\Pi\simeq_R\prod_i\operatorname{range}b_i\).
No range-comparison outcome or exact-products premise is assumed.

Source: derived here.
-/
def piRelationCoefficientRangeChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    LinearMap.range (relationQuotientEnd (piRelationPair A x)) ≃ₗ[R]
      ∀ i, LinearMap.range (relationQuotientEnd (x i)) :=
  LinearEquiv.ofBijective (piRelationCoefficientRangeMap A x)
    (piRelationCoefficientRangeMap_bijective A x)

end MathlibExt.PiRelationRange

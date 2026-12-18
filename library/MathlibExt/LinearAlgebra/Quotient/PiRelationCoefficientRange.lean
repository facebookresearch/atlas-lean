/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientKernels

/-!
# Actual ranges of original indexed coefficient actions

The original quotient component chart carries the actual coupled operator
range to the range of the actual component Pi operator. Component range
witnesses then identify that range with the product of the original ranges.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vN

namespace MathlibExt.PiRelationRange

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Actual indexed linear-map range is the product of its component ranges.**
For a ring \(R\), an index type \(I\), and \(f_i:P_i\to_R N_i\), one has
\(\operatorname{range}(\prod_i f_i)=\prod_i\operatorname{range}(f_i)\) as
submodules of the original \(\prod_iN_i\). Actual component preimages assemble
into an original \(\prod_iP_i\) witness; no finite-product exactness is assumed.

Source: derived here.
-/
theorem piMap_range (f : ∀ i, P i →ₗ[R] N i) :
    LinearMap.range (LinearMap.piMap f) =
      Submodule.pi Set.univ (fun i => LinearMap.range (f i)) := by
  classical
  apply Submodule.ext
  intro n
  constructor
  · rintro ⟨p, rfl⟩
    change ∀ i, i ∈ Set.univ → f i (p i) ∈ LinearMap.range (f i)
    exact fun i _ => ⟨p i, rfl⟩
  · intro hn
    have hi : ∀ i, ∃ p : P i, f i p = n i := fun i => hn i (Set.mem_univ i)
    choose p hp using hi
    exact ⟨p, funext hp⟩

/-- **Original indexed quotient chart transports the actual coefficient range.**
Let \(A_i:P_i\to_R N_i\), \(x_i\in\operatorname{relationEndPairs}(A_i)\),
\(C_i=N_i/\operatorname{range} A_i\), and
\(C_\Pi=(\prod_iN_i)/\operatorname{range} A_\Pi\).
Put \(b_\Pi=\operatorname{relationQuotientEnd}(\Phi(x))\),
\(b_i=\operatorname{relationQuotientEnd}(x_i)\), and let \(c:C_\Pi\simeq_R\prod_iC_i\)
be the earned original quotient chart. Then
\((\operatorname{range} b_\Pi).\mathrm{map}(c)=\operatorname{range}(\prod_i b_i)\).

Source: derived here.
-/
theorem piRelationCoefficientRange_image (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (LinearMap.range (relationQuotientEnd (piRelationPair A x))).map
        (piRelationQuotientChart A).toLinearMap =
      LinearMap.range (LinearMap.piMap (fun i => relationQuotientEnd (x i))) := by
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨q, ⟨z, rfl⟩, hv⟩
    refine ⟨piRelationQuotientChart A z, ?_⟩
    exact (LinearMap.congr_fun (piRelationQuotientChart_action A x) z).symm.trans hv
  · rintro ⟨u, hu⟩
    let z := (piRelationQuotientChart A).symm u
    refine ⟨relationQuotientEnd (piRelationPair A x) z, ⟨z, rfl⟩, ?_⟩
    calc
      piRelationQuotientChart A (relationQuotientEnd (piRelationPair A x) z) =
          LinearMap.piMap (fun i => relationQuotientEnd (x i)) (piRelationQuotientChart A z) :=
        LinearMap.congr_fun (piRelationQuotientChart_action A x) z
      _ = v := by
        dsimp only [z]
        rw [LinearEquiv.apply_symm_apply]
        exact hu

/-- **Original coefficient range has its exact component submodule model.**
For the original presentations and paired actions above, the same chart satisfies
\((\operatorname{range} b_\Pi).\mathrm{map}(c)=\prod_i\operatorname{range} b_i\).
The right side is the native Pi submodule of the original component quotient modules.

Source: derived here.
-/
theorem piRelationCoefficientRange_components (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (LinearMap.range (relationQuotientEnd (piRelationPair A x))).map
        (piRelationQuotientChart A).toLinearMap =
      Submodule.pi Set.univ (fun i => LinearMap.range (relationQuotientEnd (x i))) := by
  rw [piRelationCoefficientRange_image, piMap_range]

end MathlibExt.PiRelationRange

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientMappedHomologyRetracts
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSplitCoefficientArrows

/-!
# Native coefficient retractions transfer genuine nonflat homology failures

The original unbounded mod-four double complex is exact, so its zero-to-complex
map is a native quasi-isomorphism. The actual one-coordinate quotient tensor image
has nonzero homology and does not preserve this map. Its native coefficient inclusion
and projection make it a retract of the two-coordinate tensor image. Consequently
the actual two-coordinate image also has nonzero homology and fails to preserve the
original quasi-isomorphism. No mapped projectivity or expected lift is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourTensorRetractHomologyFailures

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective
open MathlibExtTest.ModFourTensorProjectiveObstruction
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows

private instance : T.Additive := by infer_instance
private instance : U.Additive := by infer_instance

/-- **The actual mapped one-coordinate homology is a native retract of the two-coordinate image.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, $V=M^2$, native nonflat tensor
functors $T=M\otimes_R-$, $U=V\otimes_R-$, actual inclusion/projection
$\iota:T\to U$, $\pi:U\to T$ with $\iota;\pi=\mathrm{id}_T$, and original
unbounded $K^n=R,d_K=2$. For every $n\in\mathbb Z$, the native maps give
$\operatorname{Retract}(H^n(TK),H^n(UK))$.
These are actual mapped homology objects, not presumed images of original homology.

Source: derived here. -/
def mapped_tensor_homology_retract (n : ℤ) :
    Retract (((T.mapHomologicalComplex (.up ℤ)).obj doubleComplex).homology n)
      (((U.mapHomologicalComplex (.up ℤ)).obj doubleComplex).homology n) :=
  coefficientMappedHomologyRetract T U inclusionCoefficient projectionCoefficient
    inclusion_projection_coefficient doubleComplex n

/-- **The actual two-coordinate tensor image has nonzero native homology in every degree.**
For $R=\mathbb Z/4$, native quotient tensor functors $T,U$, actual coefficient
retraction and original exact unbounded $K^n=R,d=2$, one has
$H^n(UK)\ne0$ for every $n\in\mathbb Z$. If it were zero, the actual native
homology retract would force $H^n(TK)=0$, contrary to the published genuine
one-coordinate tensor obstruction.

Source: derived here. -/
lemma vector_mapped_homology_not_isZero (n : ℤ) :
    ¬ IsZero (((U.mapHomologicalComplex (.up ℤ)).obj doubleComplex).homology n) := by
  intro h
  exact mappedDoubleComplex_homology_not_isZero n
    (coefficientMappedHomology_isZero_of_retract T U inclusionCoefficient
      projectionCoefficient inclusion_projection_coefficient doubleComplex n h)

/-- **The actual two-coordinate tensor image is nonexact in every integer degree.**
Fix $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$ with quotient action, native
$U=V\otimes_R-$ and original exact unbounded $K^n=R,d=2$.
Then $UK$ is not exact at any $n\in\mathbb Z$. Native exactness would make its
actual homology zero, contradicted by the preceding coefficient-retraction obstruction.

Source: derived here. -/
lemma vector_mapped_not_exactAt (n : ℤ) :
    ¬ ((U.mapHomologicalComplex (.up ℤ)).obj doubleComplex).ExactAt n := by
  intro h
  exact vector_mapped_homology_not_isZero n h.isZero_homology

/-- **The original zero-to-double-complex map is a genuine native quasi-isomorphism.**
For $R=\mathbb Z/4$ and the original unbounded exact $K^n=R,d=2$,
the actual map $q:0\to K$ is a native quasi-isomorphism. The published original
exactness proves it; no property of a coefficient image is assumed.

Source: derived here. -/
lemma original_zero_map_quasiIso :
    _root_.QuasiIso (0 : (0 : CochainComplex C ℤ) ⟶ doubleComplex) :=
  zero_to_doubleComplex_quasiIso

/-- **The actual two-coordinate tensor image fails to preserve the original quasi-isomorphism.**
Fix $R=\mathbb Z/4$, native quotient tensor functors $T,U$, actual natural
$\iota;\pi=\mathrm{id}_T$ and the original native quasi-isomorphism $q:0\to K$
for unbounded $K^n=R,d=2$. The actual $Uq$ is not a native quasi-isomorphism.
Otherwise the native mapped-arrow retract would make $Tq$ quasi-isomorphic,
contradicting the published one-coordinate nonflat control. No source or mapped
projectivity, full functor or expected homology comparison is used.

Source: derived here. -/
lemma vector_zero_map_not_quasiIso :
    ¬ _root_.QuasiIso ((U.mapHomologicalComplex (.up ℤ)).map
      (0 : (0 : CochainComplex C ℤ) ⟶ doubleComplex)) := by
  intro h
  letI := h
  exact tensor_zero_to_doubleComplex_not_quasiIso
    (coefficientMappedQuasiIso_of_retract T U inclusionCoefficient projectionCoefficient
      inclusion_projection_coefficient (0 : (0 : CochainComplex C ℤ) ⟶ doubleComplex))

end MathlibExtTest.ModFourTensorRetractHomologyFailures

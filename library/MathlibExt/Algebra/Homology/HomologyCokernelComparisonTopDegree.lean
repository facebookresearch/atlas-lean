/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCokernelComparison
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonZeroRightMap
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Right exact homology comparison at the top cochain degree

The actual outgoing cochain differential at a terminal degree is zero.
The target-cokernel inverse therefore gives an isomorphism for the general
comparison in that degree. A strict upper term bound earns the zero
differential; no lower bound, kernel preservation or expected comparison
isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive] (i : ℤ)
  [PreservesColimit (parallelPair (K.sc i).toCycles 0) F]

/-- The actual zero outgoing differential yields an isomorphism of cochain homology. -/
def homologyCokernelComparisonIsoOfOutgoingZero (hi : K.d i (i + 1) = 0) :
    F.obj (K.homology i) ≅ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i :=
  ShortComplex.homologyCokernelComparisonIsoOfZeroG (K.sc i) F
    (by
      change K.d i ((ComplexShape.up ℤ).next i) = 0
      simpa using hi)

/-- The terminal-degree isomorphism retains the general actual homology comparison. -/
@[simp]
lemma homologyCokernelComparisonIsoOfOutgoingZero_hom (hi : K.d i (i + 1) = 0) :
    (homologyCokernelComparisonIsoOfOutgoingZero K F i hi).hom =
      HomologicalComplex.homologyCokernelComparison (ComplexShape.up ℤ) K F i := rfl

variable [K.IsStrictlyLE i]

/-- The strict upper term bound earns the original zero outgoing differential. -/
lemma outgoing_differential_zero_of_isStrictlyLE : K.d i (i + 1) = 0 :=
  (isZero_of_isStrictlyLE (K := K) i (i + 1) (by omega)).eq_of_tgt _ _

/-- Right exact comparison at the actual top degree is invertible without kernel preservation. -/
def homologyCokernelComparisonIsoAtTopDegree :
    F.obj (K.homology i) ≅ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i :=
  homologyCokernelComparisonIsoOfOutgoingZero K F i
    (outgoing_differential_zero_of_isStrictlyLE K i)

/-- The native top-degree comparison is the homomorphism of the constructed isomorphism. -/
@[simp]
lemma homologyCokernelComparisonIsoAtTopDegree_hom :
    (homologyCokernelComparisonIsoAtTopDegree K F i).hom =
      HomologicalComplex.homologyCokernelComparison (ComplexShape.up ℤ) K F i := rfl

/-- The actual term bound and local cokernel preservation earn top comparison
invertibility. -/
lemma homologyCokernelComparison_isIso_at_top_degree :
    IsIso (HomologicalComplex.homologyCokernelComparison (ComplexShape.up ℤ) K F i) := by
  change IsIso (homologyCokernelComparisonIsoAtTopDegree K F i).hom
  infer_instance

end CochainComplex

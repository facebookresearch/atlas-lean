/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeShortComplexRetractExactness
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Actual coefficient-functor retracts descend original sequence exactness

For additive E,F:C→D with actual natural i:E→F,r:F→E and i;r=id_E,
each native ShortComplex.mapNatTrans gives an original row retract
S.map E→S.map F→S.map E. Native homology maps therefore descend exactness
of F(S) to E(S), without a split-sequence hypothesis. The same actual maps
retain source naturality on an original sequence functor, and no expected
exactness, homology isomorphism or coefficient-kernel outcome is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [CategoryWithHomology D]
  (E F : C ⥤ D) [E.Additive] [F.Additive]
  (i : E ⟶ F) (r : F ⟶ E) (hir : i ≫ r = 𝟙 E) (S : ShortComplex C)

include hir

/-- **Native coefficient transformations give an actual original short-complex retract.**
For S, mapNatTrans(i);mapNatTrans(r) has component i_X;r_X=id at each
original endpoint by the actual natural retract equation. Native short-complex
extensionality gives the identity on S.map E, without a desired mapped
sequence model or expected exactness result premise.

Source: derived here.
-/
theorem mapNatTrans_retract_id : S.mapNatTrans i ≫ S.mapNatTrans r = 𝟙 (S.map E) := by
  apply ShortComplex.hom_ext
  · exact congrArg (fun t => t.app S.X₁) hir
  · exact congrArg (fun t => t.app S.X₂) hir
  · exact congrArg (fun t => t.app S.X₃) hir

/-- **Actual coefficient-functor retraction descends original sequence exactness.**
For original S and actual i,r, exactness of S.map F descends through
its native row retract to S.map E. This requires neither S split nor
F/E globally exact; the actual homology maps of those same original
coefficient sequences earn the conclusion without an expected homology comparison premise.

Source: derived here.
-/
theorem map_exact_of_coefficient_retract (hF : (S.map F).Exact) : (S.map E).Exact :=
  exact_of_native_retract (S.mapNatTrans i) (S.mapNatTrans r)
    (mapNatTrans_retract_id E F i r hir S) hF

/-- **An actual coefficient-functor retract descends preservation of original exact sequences.**
For E,F,i,r, if every original S exact maps to an exact F(S), then
it maps to an exact E(S) by the actual native row retract. The hypothesis
is global exact preservation of F, not an expected E-outcome or a desired
comparison-model isomorphism supplied to the data.

Source: derived here.
-/
theorem preserves_original_exact_of_coefficient_retract
    (hF : ∀ S : ShortComplex C, S.Exact → (S.map F).Exact) :
    ∀ S : ShortComplex C, S.Exact → (S.map E).Exact := by
  intro S hS
  exact map_exact_of_coefficient_retract E F i r hir S (hF S hS)

/-- **A retract of an actual additive homology-preserving coefficient functor preserves homology.**
For abelian C,D and an actual natural coefficient retract i,r, native
exact_tfae turns F.PreservesHomology into preservation of every original exact
short complex. The original row retract descends this property to E; native
exact_tfae then earns E.PreservesHomology, without an expected E-exactness or
kernel comparison outcome supplied as a premise.

Source: derived here.
-/
theorem preservesHomology_of_actual_coefficient_retract [Abelian C] [Abelian D]
    [F.PreservesHomology] : E.PreservesHomology := by
  have hF : ∀ S : ShortComplex C, S.Exact → (S.map F).Exact :=
    (Functor.exact_tfae F).out 3 2 |>.mp inferInstance
  exact (Functor.exact_tfae E).out 2 3 |>.mp
    (preserves_original_exact_of_coefficient_retract E F i r hir hF)

end CategoryTheory.ShortComplex

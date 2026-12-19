/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Actual short-complex retracts descend exactness through native homology maps

For original short complexes S,T with native homology and actual maps i:S→T,
r:T→S satisfying i;r=id_S, native homology maps satisfy the same actual
retraction equation. If T is exact, its homology is zero, so the original
homology identity of S factors through zero and S is exact. No expected
homology isomorphism or exactness outcome is supplied; actual original maps
and the structural retraction equation suffice in arbitrary categories with homology.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]
  (i : S ⟶ T) (r : T ⟶ S) (hir : i ≫ r = 𝟙 S)

include hir

/-- **Native homology maps retain the actual original short-complex retraction.**
For original i,r with i;r=id, native homologyMap composition and identity
give H(i);H(r)=id_H(S). This is functoriality on the same original
complexes, not an assumed homology comparison isomorphism or result field.

Source: derived here.
-/
theorem homologyMap_retract_id : homologyMap i ≫ homologyMap r = 𝟙 S.homology := by
  rw [← homologyMap_comp, hir, homologyMap_id]

/-- **A zero target homology forces zero original source homology through an actual retract.**
For i,r,hir and IsZero H(T), the actual H(i) map is zero because its
target is zero. Hence id_H(S)=H(i);H(r)=0, giving IsZero H(S) by
the native zero-identity characterization. No expected source vanishing premise is used.

Source: derived here.
-/
theorem isZero_homology_of_retract (hT : IsZero T.homology) : IsZero S.homology := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← homologyMap_retract_id i r hir, hT.eq_zero_of_tgt (homologyMap i), zero_comp]

/-- **An actual original short-complex retract descends native exactness.**
For i:S→T,r:T→S with i;r=id and native homology on S,T, exactness
of T is equivalent to zero H(T). The actual homology retract then forces
zero H(S), giving native S.Exact. No global coefficient exactness, desired
homology model or source splitting outcome is supplied.

Source: derived here.
-/
theorem exact_of_native_retract (hT : T.Exact) : S.Exact := by
  rw [S.exact_iff_isZero_homology]
  exact isZero_homology_of_retract i r hir (T.exact_iff_isZero_homology.mp hT)

/-- **Nonzero original homology prevents a retract target from being exact.**
For the same actual i,r, if H(S) is not zero, exactness of T would
descend through the actual native homology retract and force H(S)=0.
Thus original source nonvanishing obstructs target exactness, without a desired
homology comparison or assumed nonflat outcome.

Source: derived here.
-/
theorem not_exact_of_nonzero_retract_homology (hS : ¬ IsZero S.homology) : ¬ T.Exact :=
  fun hT => hS (S.exact_iff_isZero_homology.mp (exact_of_native_retract i r hir hT))

end CategoryTheory.ShortComplex

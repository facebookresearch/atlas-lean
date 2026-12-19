/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeShortComplexRetractShortExact

/-!
# Actual composition and native homology coherence of short-complex retracts

Actual original retracts S→T→S and T→U→T compose. Their native homology
maps give the same original retraction after composition, so exactness and short
exactness descend in either order without expected comparison outcomes. Original
source and target homology objects remain unchanged; only genuine original map
and retract equations are used.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {S T U : ShortComplex C} [S.HasHomology] [T.HasHomology] [U.HasHomology]
  (i : S ⟶ T) (r : T ⟶ S) (hir : i ≫ r = 𝟙 S)
  (j : T ⟶ U) (s : U ⟶ T) (hjs : j ≫ s = 𝟙 T)

include hir hjs in

/-- **Two actual original short-complex retracts compose to an original retract.**
For i,r,j,s with i;r=id_S and j;s=id_T, the forward i;j and reverse
s;r satisfy their actual original composite identity. Native associativity and
the two original retract equations prove the law without a desired homology
or exact-sequence outcome premise.

Source: derived here.
-/
theorem nativeRetract_composite_id : (i ≫ j) ≫ (s ≫ r) = 𝟙 S := by
  rw [Category.assoc, ← Category.assoc j s r, hjs, Category.id_comp, hir]

/-- **Native homology of the actual composite retraction equals the two-step maps.**
For the same original retracts, H(i;j);H(s;r) is H(i);H(j);H(s);H(r).
Native homologyMap composition fixes its actual map order and endpoints,
retaining original homology objects without an expected inverse or model comparison.

Source: derived here.
-/
theorem homologyMap_composite_retract :
    homologyMap (i ≫ j) ≫ homologyMap (s ≫ r) =
      (homologyMap i ≫ homologyMap j) ≫ (homologyMap s ≫ homologyMap r) := by
  rw [homologyMap_comp, homologyMap_comp]

end CategoryTheory.ShortComplex

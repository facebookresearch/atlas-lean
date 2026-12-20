/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CocycleHomotopyPrimitives

/-!
# Variation of actual cochain primitives

Two actual primitives of one original cocycle differ by a unique cocycle
in the preceding degree. Adding any cocycle gives another primitive.
These statements describe the affine freedom in a primitive and impose
no model or coefficient-exactness hypothesis.

The same calculation applies to primitives supplied by two native source
or target homotopies. Signed target shifts transport their difference
with the same integer unit as the incoming primitive.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P P' J J' : CochainComplex C ℤ} {m n : ℤ}

/-- Every pair of actual primitives differs by a unique ordinary cocycle. -/
lemma existsUnique_cocycle_primitive_difference (hm : m + 1 = n)
    (z : Cocycle P J n) (b b' : Cochain P J m)
    (hb : δ m n b = (z : Cochain P J n))
    (hb' : δ m n b' = (z : Cochain P J n)) :
    ∃! w : Cocycle P J m, b = b' + (w : Cochain P J m) := by
  let w : Cocycle P J m := Cocycle.mk (b - b') n hm (by
    simp only [δ_sub, hb, hb', sub_self])
  refine ⟨w, ?_, ?_⟩
  · change b = b' + (b - b')
    abel
  · intro w' hw'
    apply Subtype.ext
    change (w' : Cochain P J m) = b - b'
    rw [hw']
    abel

/-- Translation by an arbitrary cocycle preserves the actual primitive equation. -/
lemma primitive_add_cocycle (z : Cocycle P J n) (b : Cochain P J m)
    (hb : δ m n b = (z : Cochain P J n)) (w : Cocycle P J m) :
    δ m n (b + (w : Cochain P J m)) = (z : Cochain P J n) := by
  simp only [δ_add, hb, Cocycle.δ_eq_zero, add_zero]

/-- Two native target homotopies give primitives with a unique ordinary cocycle difference. -/
lemma target_homotopy_primitive_difference (z : Cocycle P J n)
    (h h' : J ⟶ J') (H H' : Homotopy h h') :
    ∃! w : Cocycle P J' (n - 1),
      (z : Cochain P J n).comp (Cochain.ofHomotopy H) (by omega) =
        (z : Cochain P J n).comp (Cochain.ofHomotopy H') (by omega) +
          (w : Cochain P J' (n - 1)) := by
  exact existsUnique_cocycle_primitive_difference (by omega)
    (z.postcomp h - z.postcomp h') _ _
    (cocycle_postcomp_homotopy_primitive z h h' H)
    (cocycle_postcomp_homotopy_primitive z h h' H')

/-- Two source homotopies retain the original degree sign in their primitive difference. -/
lemma source_homotopy_signed_primitive_difference (z : Cocycle P J n)
    (g g' : P' ⟶ P) (H H' : Homotopy g g') :
    ∃! w : Cocycle P' J (n - 1),
      n.negOnePow • (Cochain.ofHomotopy H).comp (z : Cochain P J n) (by omega) =
        n.negOnePow • (Cochain.ofHomotopy H').comp (z : Cochain P J n) (by omega) +
          (w : Cochain P' J (n - 1)) := by
  exact existsUnique_cocycle_primitive_difference (by omega)
    (z.precomp g - z.precomp g') _ _
    (cocycle_precomp_homotopy_signed_primitive z g g' H)
    (cocycle_precomp_homotopy_signed_primitive z g g' H')

/-- A signed target shift transports the actual cocycle difference of two primitives. -/
lemma primitive_difference_rightShift (b b' : Cochain P J m)
    (w : Cocycle P J m) (hw : b = b' + (w : Cochain P J m))
    (a m' : ℤ) (hm' : m' + a = m) :
    a.negOnePow • b.rightShift a m' hm' =
      a.negOnePow • b'.rightShift a m' hm' +
        (a.negOnePow • w.rightShift a m' hm' : Cocycle P (J⟦a⟧) m') := by
  rw [hw, Cochain.rightShift_add, smul_add]
  rfl

end CochainComplex.HomComplex

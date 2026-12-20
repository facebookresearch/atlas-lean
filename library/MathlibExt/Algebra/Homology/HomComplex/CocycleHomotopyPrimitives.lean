/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SignedCohomologyTargetShift
public import Lean.Elab.Tactic.Omega

/-!
# Actual primitives of cocycle homotopy differences

A native target homotopy gives a primitive for the difference between the
two postcompositions of an original cocycle. A native source homotopy gives
a primitive for the two precompositions, with the integer-degree sign.
The native signed target shift transports this same source primitive to
every integer shift.

The complexes and morphisms are original data. No injective or projective
model hypothesis, coefficient exactness or comparison isomorphism is used.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P P' J J' : CochainComplex C ℤ} {n : ℤ}

/-- The actual target homotopy cochain gives a primitive for postcomposition differences. -/
lemma cocycle_postcomp_homotopy_primitive (z : Cocycle P J n)
    (h h' : J ⟶ J') (H : Homotopy h h') :
    δ (n - 1) n
      ((z : Cochain P J n).comp (Cochain.ofHomotopy H) (by omega)) =
        (z.postcomp h - z.postcomp h' : Cochain P J' n) := by
  change δ (n - 1) n
    ((z : Cochain P J n).comp (Cochain.ofHomotopy H) (by omega)) =
      (z : Cochain P J n).comp (Cochain.ofHom h) (add_zero n) -
        (z : Cochain P J n).comp (Cochain.ofHom h') (add_zero n)
  have hd := δ_comp (z : Cochain P J n) (Cochain.ofHomotopy H)
    (show n + (-1) = n - 1 by omega) (n + 1) 0 n (by omega) rfl (by omega)
  simpa only [δ_ofHomotopy, Cocycle.δ_eq_zero, Cochain.zero_comp,
    smul_zero, add_zero, Cochain.comp_sub] using hd

/-- The original cocycle degree supplies the sign of the source-homotopy primitive. -/
lemma cocycle_precomp_homotopy_signed_primitive (z : Cocycle P J n)
    (g g' : P' ⟶ P) (H : Homotopy g g') :
    δ (n - 1) n
      (n.negOnePow • (Cochain.ofHomotopy H).comp (z : Cochain P J n) (by omega)) =
        (z.precomp g - z.precomp g' : Cochain P' J n) := by
  change δ (n - 1) n
    (n.negOnePow • (Cochain.ofHomotopy H).comp (z : Cochain P J n) (by omega)) =
      (Cochain.ofHom g).comp (z : Cochain P J n) (zero_add n) -
        (Cochain.ofHom g').comp (z : Cochain P J n) (zero_add n)
  have hd := δ_comp (Cochain.ofHomotopy H) (z : Cochain P J n)
    (show (-1) + n = n - 1 by omega) 0 (n + 1) n (by omega) (by omega) rfl
  rw [δ_units_smul, hd]
  simp only [Cocycle.δ_eq_zero, Cochain.comp_zero, zero_add, δ_ofHomotopy,
    Cochain.sub_comp, smul_smul, Int.units_mul_self, one_smul]

/-- Every target shift retains both the original source-degree sign and the shift sign. -/
lemma cocycle_precomp_homotopy_all_integer_shifted_primitive (z : Cocycle P J n)
    (g g' : P' ⟶ P) (H : Homotopy g g') (a : ℤ) :
    δ (n - 1 - a) (n - a)
      (a.negOnePow •
        (n.negOnePow • (Cochain.ofHomotopy H).comp
          (z : Cochain P J n) (show (-1) + n = n - 1 by omega)).rightShift
            a (n - 1 - a) (sub_add_cancel _ _)) =
              ((z.precomp g - z.precomp g').rightShift a (n - a) (sub_add_cancel _ _) :
                Cochain P' (J⟦a⟧) (n - a)) := by
  exact Cocycle.rightShift_boundary_primitive (z.precomp g - z.precomp g')
    (n.negOnePow • (Cochain.ofHomotopy H).comp
      (z : Cochain P J n) (show (-1) + n = n - 1 by omega))
    (cocycle_precomp_homotopy_signed_primitive z g g' H)
    (sub_add_cancel _ _) (sub_add_cancel _ _)

end CochainComplex.HomComplex

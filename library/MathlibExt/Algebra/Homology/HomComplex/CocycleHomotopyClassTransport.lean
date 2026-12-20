/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CocycleHomotopyPrimitives

/-!
# Homotopy transport of ordinary cocycle classes

Actual source and target homotopies preserve ordinary cohomology classes.
The explicit primitives give this result in every integer degree in a
preadditive category with a zero object. No K-injective, K-projective or
derived-category hypothesis is needed.

The existing signed quotient shift transports the target-homotopy equality
to every integer target shift.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P P' J J' : CochainComplex C ℤ} {n : ℤ}

/-- Target-homotopic maps give equal ordinary cocycle classes without a model hypothesis. -/
lemma cocycle_postcomp_homotopy_class (z : Cocycle P J n)
    (h h' : J ⟶ J') (H : Homotopy h h') :
    mk (z.postcomp h) = mk (z.postcomp h') := by
  rw [mk_eq_mk_iff]
  exact (mem_coboundaries_iff _ (n - 1) (by omega)).2
    ⟨(z : Cochain P J n).comp (Cochain.ofHomotopy H) (by omega),
      cocycle_postcomp_homotopy_primitive z h h' H⟩

/-- Source-homotopic maps give equal ordinary classes in every integer degree. -/
lemma cocycle_precomp_homotopy_class (z : Cocycle P J n)
    (g g' : P' ⟶ P) (H : Homotopy g g') :
    mk (z.precomp g) = mk (z.precomp g') := by
  rw [mk_eq_mk_iff]
  exact (mem_coboundaries_iff _ (n - 1) (by omega)).2
    ⟨n.negOnePow • (Cochain.ofHomotopy H).comp (z : Cochain P J n) (by omega),
      cocycle_precomp_homotopy_signed_primitive z g g' H⟩

/-- Target-homotopy class equality survives every signed target shift. -/
lemma cocycle_postcomp_homotopy_class_rightShift (z : Cocycle P J n)
    (h h' : J ⟶ J') (H : Homotopy h h') (a n' : ℤ) (hn : n' + a = n) :
    mk ((z.postcomp h).rightShift a n' hn) =
      mk ((z.postcomp h').rightShift a n' hn) := by
  have heq := congrArg (rightShiftAddHom a n' hn)
    (cocycle_postcomp_homotopy_class z h h' H)
  simpa only [rightShiftAddHom_mk] using heq

end CochainComplex.HomComplex.CohomologyClass

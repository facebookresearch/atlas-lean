/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Signed target shifts of original cochain coefficient maps

The native target shift commutes with postcomposition by the shifted original
coefficient map. Its differential has the native factor a.negOnePow. This
transports actual primitives and gives a strictly commuting square on native
cocycles, with no projectivity or coefficient invertibility assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {P J L : CochainComplex C ℤ} {n m : ℤ}

/-- Native target shifting commutes with the actual shifted cochain coefficient map. -/
lemma rightShift_cochain_coefficient (z : Cochain P J n) (h : J ⟶ L)
    (a n' : ℤ) (hn : n' + a = n) :
    (z.comp (Cochain.ofHom h) (add_zero n)).rightShift a n' hn =
      (z.rightShift a n' hn).comp (Cochain.ofHom (h⟦a⟧')) (add_zero n') := by
  apply Cochain.ext
  intro p q hpq
  have hpqa : p + n = q + a := by
    rw [← hn, ← add_assoc, hpq]
  have hleft := Cochain.rightShift_v
    (z.comp (Cochain.ofHom h) (add_zero n)) a n' hn p q hpq (q + a) hpqa
  have hright := Cochain.rightShift_v z a n' hn p q hpq (q + a) hpqa
  rw [hleft]
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  rw [hright, CochainComplex.shiftFunctor_map_f']
  change (z.v p (q + a) hpqa ≫ h.f (q + a)) ≫ 𝟙 _ =
    (z.v p (q + a) hpqa ≫ 𝟙 _) ≫ h.f (q + a)
  simp only [Category.comp_id]

/-- The differential of a shifted coefficient cochain retains the native signed factor. -/
lemma delta_rightShift_cochain_coefficient (z : Cochain P J n) (h : J ⟶ L)
    (a n' m' : ℤ) (hn : n' + a = n) (hm : m' + a = m) :
    δ n' m' ((z.comp (Cochain.ofHom h) (add_zero n)).rightShift a n' hn) =
      a.negOnePow •
        ((δ n m z).rightShift a m' hm).comp (Cochain.ofHom (h⟦a⟧')) (add_zero m') := by
  rw [Cochain.δ_rightShift (z.comp (Cochain.ofHom h) (add_zero n)) a n' m' hn m hm,
    Cochain.δ_comp_ofHom, rightShift_cochain_coefficient]

/-- An actual primitive transports through the original coefficient map and signed target shift. -/
lemma rightShift_cochain_primitive_coefficient (z : Cochain P J n) (w : Cochain P J m)
    (hz : δ n m z = w) (h : J ⟶ L)
    (a n' m' : ℤ) (hn : n' + a = n) (hm : m' + a = m) :
    δ n' m' ((z.comp (Cochain.ofHom h) (add_zero n)).rightShift a n' hn) =
      a.negOnePow •
        (w.rightShift a m' hm).comp (Cochain.ofHom (h⟦a⟧')) (add_zero m') := by
  rw [delta_rightShift_cochain_coefficient, hz]

/-- Native cocycle target shifting commutes with postcomposition by the shifted map. -/
lemma rightShift_cocycle_coefficient (z : Cocycle P J n) (h : J ⟶ L)
    (a n' : ℤ) (hn : n' + a = n) :
    (z.postcomp h).rightShift a n' hn =
      (z.rightShift a n' hn).postcomp (h⟦a⟧') := by
  apply Cocycle.ext
  exact rightShift_cochain_coefficient z.1 h a n' hn

/-- Both target-shift/coefficient orders give the same native cohomology class. -/
lemma rightShift_cocycle_coefficient_class (z : Cocycle P J n) (h : J ⟶ L)
    (a n' : ℤ) (hn : n' + a = n) :
    CohomologyClass.mk ((z.postcomp h).rightShift a n' hn) =
      CohomologyClass.mk ((z.rightShift a n' hn).postcomp (h⟦a⟧')) :=
  congrArg CohomologyClass.mk (rightShift_cocycle_coefficient z h a n' hn)

end CochainComplex.HomComplex

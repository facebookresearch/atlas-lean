/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeLocalHomologyClassPointTransport

/-!
# Original mapped class points obstruct local homology preservation

If the original row is exact, additive mapping sends its original
zero homology object to zero. A nonzero actual mapped class point then
contradicts the native local homology chart. The obstruction concerns
the actual original row and actual mapped point, and assumes no
comparison isomorphism or global tensor exactness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive] (S : ShortComplex C)

/-- Actual additive mapping retains a zero original homology object as a zero image object. -/
theorem isZero_map_original_homology (hS : IsZero S.homology) :
    IsZero (H.obj S.homology) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have h : (𝟙 S.homology) = (0 : S.homology ⟶ S.homology) := hS.eq_of_src _ _
  rw [← H.map_id, h, H.map_zero]

/-- A nonzero actual mapped class point obstructs the original native local homology chart. -/
theorem not_preservesLeftHomologyOf_of_nonzero_mapped_class
    (hS : IsZero S.homology) {P : D}
    (q : P ⟶ (S.map H).homology) (hq : q ≠ 0) :
    ¬ H.PreservesLeftHomologyOf S := by
  intro h
  letI := h
  have hz := isZero_map_original_homology H S hS
  have hq' : q ≫ (S.mapHomologyIso H).hom = 0 := hz.eq_of_tgt _ _
  apply hq
  apply (cancel_mono (S.mapHomologyIso H).hom).mp
  simpa only [Category.zero_comp] using hq'

/-- Exactness of the original row and a nonzero mapped point give the same local obstruction. -/
theorem not_preservesLeftHomologyOf_of_exact_original_nonzero_mapped_class
    (hS : S.Exact) {P : D} (q : P ⟶ (S.map H).homology) (hq : q ≠ 0) :
    ¬ H.PreservesLeftHomologyOf S := by
  apply not_preservesLeftHomologyOf_of_nonzero_mapped_class H S
    ((exact_iff_isZero_homology S).mp hS) q hq

/-- Original exactness and a nonzero mapped class point rule out global homology preservation. -/
theorem not_preservesHomology_of_exact_original_nonzero_mapped_class
    (hS : S.Exact) {P : D} (q : P ⟶ (S.map H).homology) (hq : q ≠ 0) :
    ¬ H.PreservesHomology := by
  intro h
  letI := h
  exact not_preservesLeftHomologyOf_of_exact_original_nonzero_mapped_class H S hS q hq
    (inferInstance : H.PreservesLeftHomologyOf S)

end CategoryTheory.ShortComplex

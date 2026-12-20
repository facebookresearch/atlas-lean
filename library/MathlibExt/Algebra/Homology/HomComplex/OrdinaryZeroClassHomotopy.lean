/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Lean.Elab.Tactic.Omega

/-!
# Degree-zero ordinary classes and actual homotopies

The native cocycle and homotopy constructors identify equality of ordinary
degree-zero classes with an actual homotopy between the original complex
maps. In particular the identity class is zero exactly when the complex
has a contracting homotopy.

In an abelian category that contraction supplies both native model
properties. These statements use ordinary cohomology, with no derived
comparison, resolution or source-projectivity hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped ZeroObject

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P J : CochainComplex C ℤ}

/-- Ordinary zero-degree classes are equal exactly when the original maps are homotopic. -/
lemma mk_ofHom_eq_iff_homotopy (f g : P ⟶ J) :
    mk (Cocycle.ofHom f) = mk (Cocycle.ofHom g) ↔ Nonempty (Homotopy f g) := by
  rw [mk_eq_mk_iff,
    mem_coboundaries_iff (Cocycle.ofHom f - Cocycle.ofHom g) (-1) (by omega)]
  constructor
  · rintro ⟨b, hb⟩
    change δ (-1) 0 b = Cochain.ofHom f - Cochain.ofHom g at hb
    refine ⟨(Cochain.equivHomotopy f g).symm ⟨b, ?_⟩⟩
    rw [hb, sub_add_cancel]
  · rintro ⟨H⟩
    exact ⟨Cochain.ofHomotopy H, δ_ofHomotopy H⟩

/-- An original ordinary class is zero exactly when its map is null-homotopic. -/
lemma mk_ofHom_eq_zero_iff_homotopy (f : P ⟶ J) :
    mk (Cocycle.ofHom f) = 0 ↔ Nonempty (Homotopy f 0) := by
  have hz : Cocycle.ofHom (0 : P ⟶ J) = 0 := by
    apply Subtype.ext
    exact Cochain.ofHom_zero
  simpa only [hz, mk_zero] using mk_ofHom_eq_iff_homotopy f 0

section Abelian

variable [Abelian C]

/-- A zero ordinary identity class gives an actual homotopy equivalence to the zero complex. -/
lemma exists_zero_homotopyEquiv_of_identity_class_eq_zero
    (h : mk (Cocycle.ofHom (𝟙 P)) = 0) :
    Nonempty (HomotopyEquiv P (0 : CochainComplex C ℤ)) := by
  obtain ⟨H⟩ := (mk_ofHom_eq_zero_iff_homotopy (𝟙 P)).1 h
  exact ⟨{ hom := 0, inv := 0
           homotopyHomInvId := by simpa only [zero_comp] using H.symm
           homotopyInvHomId := Homotopy.ofEq ((isZero_zero _).eq_of_src _ _) }⟩

/-- A zero original ordinary identity class earns K-projectivity. -/
lemma isKProjective_of_identity_class_eq_zero (h : mk (Cocycle.ofHom (𝟙 P)) = 0) :
    P.IsKProjective := by
  obtain ⟨E⟩ := exists_zero_homotopyEquiv_of_identity_class_eq_zero h
  letI : (0 : CochainComplex C ℤ).IsKProjective :=
    { nonempty_homotopy_zero := fun f _ ↦
        ⟨Homotopy.ofEq ((isZero_zero _).eq_zero_of_src f)⟩ }
  exact E.symm.isKProjective

/-- A zero original ordinary identity class also earns K-injectivity. -/
lemma isKInjective_of_identity_class_eq_zero (h : mk (Cocycle.ofHom (𝟙 P)) = 0) :
    P.IsKInjective := by
  obtain ⟨E⟩ := exists_zero_homotopyEquiv_of_identity_class_eq_zero h
  letI : (0 : CochainComplex C ℤ).IsKInjective :=
    { nonempty_homotopy_zero := fun f _ ↦
        ⟨Homotopy.ofEq ((isZero_zero _).eq_zero_of_tgt f)⟩ }
  exact E.symm.isKInjective

end Abelian

end CochainComplex.HomComplex.CohomologyClass

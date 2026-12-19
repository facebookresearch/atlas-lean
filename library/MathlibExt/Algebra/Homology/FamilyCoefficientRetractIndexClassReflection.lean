/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FamilyCoefficientRetractNativeHomology
public import MathlibExt.Algebra.Homology.FamilyQuasiIsoIndexRetractCoverage

/-!
# Coefficient retracts and covered original homology class reflection

A structural coefficient retract E◁H gives actual split homology maps
on every mapped original complex. Native index-object retract coverage
detects the full family of mapped class points. Their combination reflects
zero and equality of original E-homology points from selected H-homology
points, without flatness, exactness or a supplied homology comparison Iso.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace HomologicalComplex

universe uK vK uJ vJ uD vD uA vA uI

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  {ι : Type uI} {c : ComplexShape ι}
  (L : K ⥤ J) (cover : ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)))
  (E H : D ⥤ A) [E.Additive] [H.Additive]
  (i : E ⟶ H) (r : H ⟶ E) (hir : i ≫ r = 𝟙 E)
  (F : J ⥤ HomologicalComplex D c) (n : ι)

local notation "FE" => F ⋙ E.mapHomologicalComplex c ⋙ homologyFunctor A c n
local notation "FH" => F ⋙ H.mapHomologicalComplex c ⋙ homologyFunctor A c n
local notation "I" => whiskerRight (whiskerLeft F (NatTrans.mapHomologicalComplex i c))
  (homologyFunctor A c n)
local notation "R" => whiskerRight (whiskerLeft F (NatTrans.mapHomologicalComplex r c))
  (homologyFunctor A c n)

include hir

/-- **The actual structural coefficient retract retains the full original homology family.**
For E,H,i,r,hir,F,n as above, the natural homology maps I:FE→FH
and R:FH→FE satisfy I;R=id_FE at every original index object.
The original coefficient split identity earns this equation by native
mapped-complex and homology functoriality, with no exactness premise.

Source: derived here.
-/
theorem coefficientRetract_familyHomology_split_identity : I ≫ R = 𝟙 FE := by
  apply NatTrans.ext
  funext j
  exact coefficientRetract_homology_split_identity c E H i r hir (F.obj j) n

/-- **The forward original coefficient-retract homology family map is monic.**
For E,H,i,r,hir,F,n, each I_j has the native return homology map
R_j as a left inverse. The componentwise original split identity earns
Mono I, without faithful coefficient mapping or an index-cover assumption.

Source: derived here.
-/
theorem coefficientRetract_familyHomology_forward_mono : Mono I := by
  apply (NatTrans.mono_iff_mono_app I).mpr
  intro j
  exact coefficientRetract_homology_forward_mono c E H i r hir (F.obj j) n

include cover

variable {P : J ⥤ A}

/-- **Selected H-homology values reflect zero of an original E-homology family point.**
For L,cover and the actual coefficient retract, let q:P→FE be an
original natural homology point. It is zero exactly when every selected
component (q;I)_Lk is zero. Native index retract coverage gives q;I=0;
the earned coefficient-retract monomorphism then reflects q=0.

Source: derived here.
-/
theorem coefficientRetract_familyClass_zero_iff_selected
    (q : P ⟶ FE) : q = 0 ↔ ∀ k : K, (q ≫ I).app (L.obj k) = 0 := by
  have hI : Mono I := coefficientRetract_familyHomology_forward_mono E H i r hir F n
  letI := hI
  constructor
  · intro h k
    rw [h, Limits.zero_comp]
    rfl
  · intro h
    have hz : q ≫ I = 0 :=
      (natTrans_zero_iff_retract_covered_components L cover (q ≫ I)).mpr h
    apply (cancel_mono I).mp
    simpa only [Limits.zero_comp] using hz

/-- **Selected H-homology values reflect equality of original E-homology family points.**
For original q,p:P→FE and the same structural data, equality of all
selected components of q;I and p;I is equivalent to q=p. Actual index
retract coverage reflects equality of the transformed natural points, then
the coefficient split identity cancels I without a pointwise outcome premise.

Source: derived here.
-/
theorem coefficientRetract_familyClass_eq_iff_selected
    (q p : P ⟶ FE) : q = p ↔
      ∀ k : K, (q ≫ I).app (L.obj k) = (p ≫ I).app (L.obj k) := by
  constructor
  · intro h k
    rw [h]
  · intro h
    letI : Mono I := coefficientRetract_familyHomology_forward_mono E H i r hir F n
    apply (cancel_mono I).mp
    exact (natTrans_eq_iff_retract_covered_components L cover (q ≫ I) (p ≫ I)).mpr h

/-- **A nonzero original E-homology family point survives at some selected H-homology component.**
For q:P→FE with q≠0, structural coefficient retraction and actual index
coverage force some k with (q;I)_Lk≠0. The witness is selected only
after proving it exists from the original natural point; no expected
nonzero component or coefficient comparison Iso is assumed.

Source: derived here.
-/
theorem coefficientRetract_familyClass_exists_selected_ne_zero
    (q : P ⟶ FE) (hq : q ≠ 0) : ∃ k : K, (q ≫ I).app (L.obj k) ≠ 0 := by
  by_contra h
  apply hq
  apply (coefficientRetract_familyClass_zero_iff_selected L cover E H i r hir F n q).mpr
  intro k
  by_contra hk
  exact h ⟨k, hk⟩

end HomologicalComplex

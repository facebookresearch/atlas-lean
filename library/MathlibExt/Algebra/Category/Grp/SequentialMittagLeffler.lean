/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMittagLeffler
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import MathlibExt.Algebra.Homology.LimOneMittagLeffler

/-!
# Mittag--Leffler vanishing of sequential lim-one in abelian groups

For an inverse sequence of abelian groups satisfying Mittag--Leffler, every
tuple is a standard `1 - shift` difference.  The proof identifies the
underlying tower of types with `LimOne.towerFunctor` of the successor maps and
applies `LimOne.differenceMap_surjective_of_isMittagLeffler`.  Surjectivity
makes the accepted sequential difference epi, so the existing generic cokernel
theorem gives zero concrete sequential `lim¹`.

The tuple-preimage theorem is stated literally on dependent functions so the
same proof can be reused after forgetting a module tower to abelian groups.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AddCommGrpCat

/-- Every tuple in a Mittag--Leffler inverse sequence of abelian groups is a
literal `1 - shift` difference.  This dependent-function form is the shared
low-level bridge for module towers. -/
theorem exists_oneSubShift_preimage_of_isMittagLeffler
    (A : ℕᵒᵖ ⥤ AddCommGrpCat.{u})
    (hA : A.IsSequentialMittagLeffler)
    (b : ∀ n : ℕ, A.obj (op n)) :
    ∃ a : ∀ n : ℕ, A.obj (op n), ∀ n : ℕ,
      a n - A.map (homOfLE (Nat.le_succ n)).op (a (n + 1)) = b n := by
  let f (n : ℕ) : A.obj (op (n + 1)) →+ A.obj (op n) :=
    (A.map (homOfLE (Nat.le_succ n)).op).hom
  let τ : A ⋙ forget AddCommGrpCat ⟶ LimOne.towerFunctor (A := fun n => A.obj (op n)) f :=
    NatTrans.ofOpSequence (fun n => 𝟙 (A.obj (op n) : Type u)) fun n => by
      have h : (LimOne.towerFunctor (A := fun n => A.obj (op n)) f).map
          (homOfLE (Nat.le_succ n)).op = TypeCat.ofHom (f n) :=
        Functor.ofOpSequence_map_homOfLE_succ _ n
      exact h.symm
  have : ∀ j, IsIso (τ.app j) := fun j => inferInstanceAs (IsIso (𝟙 _))
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  obtain ⟨a, ha⟩ := LimOne.differenceMap_surjective_of_isMittagLeffler
    ((LimOne.isMittagLeffler_iff_towerFunctor f).2 (hA.of_iso (asIso τ))) b
  exact ⟨a, fun n => congrFun ha n⟩

/-- The standard sequential difference of a Mittag--Leffler inverse sequence
of abelian groups is an epimorphism. -/
theorem epi_sequentialDifference_of_isMittagLeffler
    (A : ℕᵒᵖ ⥤ AddCommGrpCat.{u})
    (hA : A.IsSequentialMittagLeffler) :
    Epi (sequentialDifference A) := by
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro b
  let Z : ℕ → AddCommGrpCat.{u} := fun n => A.obj (op n)
  let e := Limits.Concrete.productEquiv Z
  obtain ⟨a, ha⟩ :=
    exists_oneSubShift_preimage_of_isMittagLeffler A hA (e b)
  refine ⟨e.symm a, ?_⟩
  apply e.injective
  funext n
  have h := ConcreteCategory.congr_hom
    (sequentialDifference_π A n) (e.symm a)
  have hcoord :
      e (sequentialDifference A (e.symm a)) n =
        a n - A.map (homOfLE (Nat.le_succ n)).op (a (n + 1)) := by
    change
      Pi.π (fun j : ℕ => A.obj (op j)) n
          (sequentialDifference A (e.symm a)) =
        Pi.π (fun j : ℕ => A.obj (op j)) n (e.symm a) -
          A.map (homOfLE (Nat.le_succ n)).op
            (Pi.π (fun j : ℕ => A.obj (op j)) (n + 1) (e.symm a)) at h
    simpa only [e, Z, Limits.Concrete.productEquiv_apply_apply,
      Limits.Concrete.productEquiv_symm_apply_π] using h
  rw [hcoord, ha n]

/-- A Mittag--Leffler inverse sequence of abelian groups has zero concrete
sequential `lim¹`. -/
theorem isZero_sequentialLimOne_of_isMittagLeffler
    (A : ℕᵒᵖ ⥤ AddCommGrpCat.{u})
    (hA : A.IsSequentialMittagLeffler) :
    IsZero (sequentialLimOne A) :=
  @CategoryTheory.Limits.isZero_sequentialLimOne_of_epi
    AddCommGrpCat.{u} _ _ _ _ A
      (epi_sequentialDifference_of_isMittagLeffler A hA)

/-- Eventually epimorphic successor transitions imply the
Mittag--Leffler condition for an inverse sequence of abelian groups. -/
theorem isMittagLeffler_of_eventually_transition_epi
    (A : ℕᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Epi (A.map (homOfLE (Nat.le_succ n)).op)) :
    A.IsSequentialMittagLeffler := by
  apply CategoryTheory.Functor.isMittagLeffler_of_eventually_surjective_transition
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  let _ : Epi (A.map (homOfLE (Nat.le_succ n)).op) := hN n hn
  exact (AddCommGrpCat.epi_iff_surjective _).1 inferInstance

/-- Epimorphic successor transitions imply the Mittag--Leffler condition for
an inverse sequence of abelian groups. -/
theorem isMittagLeffler_of_transition_epi
    (A : ℕᵒᵖ ⥤ AddCommGrpCat.{u})
    [∀ n : ℕ, Epi (A.map (homOfLE (Nat.le_succ n)).op)] :
    A.IsSequentialMittagLeffler :=
  isMittagLeffler_of_eventually_transition_epi A
    ⟨0, fun _ _ => inferInstance⟩

/-- Eventually epimorphic successor transitions give zero concrete
sequential `lim¹` for an inverse sequence of abelian groups. -/
theorem isZero_sequentialLimOne_of_eventually_transition_epi
    (A : ℕᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Epi (A.map (homOfLE (Nat.le_succ n)).op)) :
    IsZero (sequentialLimOne A) :=
  isZero_sequentialLimOne_of_isMittagLeffler A
    (isMittagLeffler_of_eventually_transition_epi A h)

/-- Epimorphic successor transitions give zero concrete sequential `lim¹`
for an inverse sequence of abelian groups. -/
theorem isZero_sequentialLimOne_of_transition_epi
    (A : ℕᵒᵖ ⥤ AddCommGrpCat.{u})
    [∀ n : ℕ, Epi (A.map (homOfLE (Nat.le_succ n)).op)] :
    IsZero (sequentialLimOne A) :=
  isZero_sequentialLimOne_of_isMittagLeffler A
    (isMittagLeffler_of_transition_epi A)

end AddCommGrpCat

end

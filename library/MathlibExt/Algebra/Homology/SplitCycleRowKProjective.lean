/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRowHomotopyModel
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# K-projectivity and opposite K-injectivity of split-cycle rows

Extension along a shape embedding transports the split-row homotopy equivalence to integer
cochains. Projective homology objects make the zero-differential extension K-projective.
Opposite cochain duality turns these model terms into injectives and transports K-injectivity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w w'

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}

private lemma projective_extend_X (M : HomologicalComplex C c)
    [∀ i, Projective (M.X i)] (a : c.Embedding c') (i' : ι') :
    Projective ((M.extend a).X i') := by
  classical
  by_cases h : ∃ i, a.f i = i'
  · obtain ⟨i, hi⟩ := h
    exact Projective.of_iso (M.extendXIso a hi).symm (by infer_instance)
  · exact (M.isZero_extend_X a i' (fun i hi => h ⟨i, hi⟩)).projective

private lemma zeroDifferentials_extend (M : HomologicalComplex C c)
    (hd : HomologicalComplex.ZeroDifferential M) (a : c.Embedding c') (i' j' : ι') :
    (M.extend a).d i' j' = 0 := by
  classical
  by_cases hi : ∃ i, a.f i = i'
  · obtain ⟨i, hi⟩ := hi
    by_cases hj : ∃ j, a.f j = j'
    · obtain ⟨j, hj⟩ := hj
      rw [M.extend_d_eq a hi hj, hd, zero_comp, comp_zero]
    · exact (M.isZero_extend_X a j' (fun j hj' => hj ⟨j, hj'⟩)).eq_of_tgt _ _
  · exact (M.isZero_extend_X a i' (fun i hi' => hi ⟨i, hi'⟩)).eq_of_src _ _

namespace SplitCycleRows

variable {K : HomologicalComplex C c} {e : ι ≃ ι} (R : SplitCycleRows K e)
  (a : c.Embedding (ComplexShape.up ℤ)) [a.IsRelIff]

/-- Extension along a shape embedding carries the split-row homology projection to a homotopy
equivalence.

Source: derived here. -/
def extendedHomotopyEquiv :
    HomotopyEquiv (K.extend a) ((((zeroDifferentialFunctor c).obj R.H)).extend a) :=
  Classical.choose
    ((HomologicalComplex.homotopyEquivalences_extendMap_iff
      R.homologyProjection a).mpr R.homotopyEquiv.homotopyEquivalences_hom)

/-- The forward map of the extended equivalence is the extended homology projection.

Source: derived here. -/
lemma extendedHomotopyEquiv_hom :
    (R.extendedHomotopyEquiv a).hom = extendMap R.homologyProjection a :=
  Classical.choose_spec
    ((HomologicalComplex.homotopyEquivalences_extendMap_iff
      R.homologyProjection a).mpr R.homotopyEquiv.homotopyEquivalences_hom)

/-- The extended homology projection is a quasi-isomorphism.

Source: derived here. -/
lemma quasiIso_extendedHomologyProjection : QuasiIso (extendMap R.homologyProjection a) := by
  rw [← R.extendedHomotopyEquiv_hom a]
  exact (R.extendedHomotopyEquiv a).quasiIso_hom

/-- Projective homology objects give K-projectivity of the integer-cochain extension of a split-
cycle-row complex.

Source: derived here. -/
lemma isKProjective_extend (hH : ∀ i, Projective (R.H i)) :
    CochainComplex.IsKProjective (K.extend a) := by
  let M := ((zeroDifferentialFunctor c).obj R.H)
  letI : ∀ i, Projective (M.X i) := fun i => hH i
  letI : ∀ n, Projective ((M.extend a).X n) := fun n => projective_extend_X M a n
  letI : CochainComplex.IsKProjective (M.extend a) :=
    CochainComplex.isKProjective_of_projective_of_zeroDifferentials (M.extend a)
      (fun i j => zeroDifferentials_extend M (fun _ _ => rfl) a i j)
  exact (R.extendedHomotopyEquiv a).symm.isKProjective

end SplitCycleRows

end HomologicalComplex

namespace HomotopyEquiv

open CategoryTheory Opposite

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : CochainComplex C ℤ}

/-- Opposite cochain duality reverses the maps and homotopies of a homotopy equivalence.

Source: derived here. -/
def opCochain (h : HomotopyEquiv K L) :
    HomotopyEquiv ((CochainComplex.opEquivalence C).functor.obj (op L))
      ((CochainComplex.opEquivalence C).functor.obj (op K)) where
  hom := (CochainComplex.opEquivalence C).functor.map h.hom.op
  inv := (CochainComplex.opEquivalence C).functor.map h.inv.op
  homotopyHomInvId := (Homotopy.ofEq (by simp)).trans
    ((CochainComplex.homotopyOp h.homotopyInvHomId).trans (Homotopy.ofEq (by simp)))
  homotopyInvHomId := (Homotopy.ofEq (by simp)).trans
    ((CochainComplex.homotopyOp h.homotopyHomInvId).trans (Homotopy.ofEq (by simp)))

end HomotopyEquiv

namespace CochainComplex

open CategoryTheory Opposite HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma isKInjective_op_of_projective_of_zeroDifferentials
    (M : CochainComplex C ℤ) [∀ i, Projective (M.X i)]
    (hd : HomologicalComplex.ZeroDifferential M) :
    ((opEquivalence C).functor.obj (op M)).IsKInjective := by
  let L := (opEquivalence C).functor.obj (op M)
  letI : ∀ i, Injective (L.X i) := by
    intro i
    change Injective (op (M.X (-i)))
    infer_instance
  have hL : ∀ i j, L.d i j = 0 := by
    intro i j
    change (M.d (-j) (-i)).op = 0
    rw [hd, CategoryTheory.Limits.op_zero]
  exact isKInjective_of_injective_of_zeroDifferentials L hL

end CochainComplex

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory Opposite

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c} {e : ι ≃ ι}
  (R : SplitCycleRows K e) (a : c.Embedding (ComplexShape.up ℤ)) [a.IsRelIff]

/-- Projective homology objects give K-injectivity of the opposite integer-cochain extension.

Source: derived here. -/
lemma isKInjective_op_extend (hH : ∀ i, Projective (R.H i)) :
    ((CochainComplex.opEquivalence C).functor.obj (op (K.extend a))).IsKInjective := by
  let M := ((zeroDifferentialFunctor c).obj R.H)
  letI : ∀ i, Projective (M.X i) := fun i => hH i
  letI : ∀ n, Projective ((M.extend a).X n) := fun n => projective_extend_X M a n
  letI : ((CochainComplex.opEquivalence C).functor.obj (op (M.extend a))).IsKInjective :=
    CochainComplex.isKInjective_op_of_projective_of_zeroDifferentials (M.extend a)
      (fun i j => zeroDifferentials_extend M (fun _ _ => rfl) a i j)
  exact (R.extendedHomotopyEquiv a).opCochain.isKInjective

end HomologicalComplex.SplitCycleRows

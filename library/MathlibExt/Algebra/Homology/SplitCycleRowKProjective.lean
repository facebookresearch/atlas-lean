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
# Native K-projectivity and opposite K-injectivity of actual split rows

The actual row homotopy model is extended through a native embedding
into integer cochains. Its zero differentials and projective homology
terms imply native K-projectivity. The opposite cochain model has actual
injective terms; its transported homotopy equivalence gives native
K-injectivity. No boundedness or expected middle equivalence is supplied.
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
    (hd : ∀ i j, M.d i j = 0) (a : c.Embedding c') (i' j' : ι') :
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

/-- The native extension of the actual row projector is a homotopy
equivalence. The witness is obtained from the proved row equivalence and
native extension of homotopies, not from a supplied model comparison. -/
def extendedHomotopyEquiv :
    HomotopyEquiv (K.extend a) ((zeroDifferentialModel R.H c).extend a) :=
  Classical.choose
    ((HomologicalComplex.homotopyEquivalences_extendMap_iff
      R.homologyProjection a).mpr R.homotopyEquiv.homotopyEquivalences_hom)

/-- The chosen native extension equivalence has the actual extended row
projection as its forward morphism. -/
lemma extendedHomotopyEquiv_hom :
    (R.extendedHomotopyEquiv a).hom = extendMap R.homologyProjection a :=
  Classical.choose_spec
    ((HomologicalComplex.homotopyEquivalences_extendMap_iff
      R.homologyProjection a).mpr R.homotopyEquiv.homotopyEquivalences_hom)

/-- The actual extended row projection is a native quasi-isomorphism by
the constructed extended homotopy equivalence. -/
lemma quasiIso_extendedHomologyProjection : QuasiIso (extendMap R.homologyProjection a) := by
  rw [← R.extendedHomotopyEquiv_hom a]
  exact (R.extendedHomotopyEquiv a).quasiIso_hom

/-- Projective original homology summands and the actual split rows imply
native K-projectivity of their integer-cochain extension. The model's terms
are projective and its differentials are zero; no support bound is used. -/
lemma isKProjective_extend (hH : ∀ i, Projective (R.H i)) :
    CochainComplex.IsKProjective (K.extend a) := by
  let M := zeroDifferentialModel R.H c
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

/-- The explicit native opposite cochain equivalence transports the two
actual maps and their homotopies. Its source and target reverse order. -/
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
    (hd : ∀ i j, M.d i j = 0) :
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

/-- The actual opposite cochain realization of an extended split row is
natively K-injective. Projective homology terms become injective opposite
model terms, and the constructed opposite homotopy equivalence transports
that criterion. No global K-injective existence or bound is assumed. -/
lemma isKInjective_op_extend (hH : ∀ i, Projective (R.H i)) :
    ((CochainComplex.opEquivalence C).functor.obj (op (K.extend a))).IsKInjective := by
  let M := zeroDifferentialModel R.H c
  letI : ∀ i, Projective (M.X i) := fun i => hH i
  letI : ∀ n, Projective ((M.extend a).X n) := fun n => projective_extend_X M a n
  letI : ((CochainComplex.opEquivalence C).functor.obj (op (M.extend a))).IsKInjective :=
    CochainComplex.isKInjective_op_of_projective_of_zeroDifferentials (M.extend a)
      (fun i j => zeroDifferentials_extend M (fun _ _ => rfl) a i j)
  exact (R.extendedHomotopyEquiv a).opCochain.isKInjective

end HomologicalComplex.SplitCycleRows

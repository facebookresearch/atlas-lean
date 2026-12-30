/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Filtration.GradedPieceFunctor
public import Mathlib.CategoryTheory.Category.Preorder
meta import Lean.Elab.Tactic.Omega

/-!
# Finite filtered comparison from the original graded maps

A finite chain in an arbitrary filtration index category determines the
original successive graded pieces. If a coefficient is an isomorphism at
the first level and on every successive grade, the short five lemma earns
its isomorphism at every level of that chain.

For filtrations with zero bottom and full top, these level isomorphisms
earn an isomorphism on the original underlying objects. The endpoints are
properties of the given filtrations, not a supplied comparison result.
No strictness, product exactness or spectral-sequence convergence is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits

universe uC vC uI vI

namespace CategoryTheory.FilteredObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {I : Type uI} [Category.{vI} I] {n : ℕ}

/-- The successive arrow is taken from the actual finite chain in the index category. -/
abbrev adjacentChainArrow (T : Fin (n + 1) ⥤ I) (k : Fin n) :
    T.obj k.castSucc ⟶ T.obj k.succ :=
  T.map (homOfLE (show k.castSucc ≤ k.succ by
    change k.val ≤ k.val + 1
    exact Nat.le_succ _))

/-- Initial and successive grade comparisons earn every original finite-chain level. -/
theorem isIso_natTrans_app_of_finite_grades (T : Fin (n + 1) ⥤ I)
    {F G : FilteredObject C I} (f : F ⟶ G)
    [IsIso (f.natTrans.app (T.obj 0))]
    (hgrades : ∀ k : Fin n,
      IsIso ((gradedPieceFunctor (adjacentChainArrow T k)).map f))
    (k : Fin (n + 1)) : IsIso (f.natTrans.app (T.obj k)) := by
  induction k using Fin.induction with
  | zero => infer_instance
  | succ k ih =>
    letI := ih
    letI := hgrades k
    exact isIso_step_of_isIso_source_and_grade (adjacentChainArrow T k) f

/-- Zero bottom, full top and original graded isomorphisms detect the underlying coefficient. -/
theorem isIso_hom_of_zero_bottom_full_top_and_finite_grades (T : Fin (n + 1) ⥤ I)
    {F G : FilteredObject C I} (f : F ⟶ G)
    (hF : IsZero (F.filtration.obj (T.obj 0)))
    (hG : IsZero (G.filtration.obj (T.obj 0)))
    [IsIso (F.filtration.ι.app (T.obj (Fin.last n)))]
    [IsIso (G.filtration.ι.app (T.obj (Fin.last n)))]
    (hgrades : ∀ k : Fin n,
      IsIso ((gradedPieceFunctor (adjacentChainArrow T k)).map f)) : IsIso f.hom := by
  letI := hF.isIso hG (f.natTrans.app (T.obj 0))
  letI := isIso_natTrans_app_of_finite_grades T f hgrades (Fin.last n)
  let eF := asIso (F.filtration.ι.app (T.obj (Fin.last n)))
  let eG := asIso (G.filtration.ι.app (T.obj (Fin.last n)))
  have hf : f.hom = eF.inv ≫ f.natTrans.app (T.obj (Fin.last n)) ≫ eG.hom := by
    apply (cancel_epi eF.hom).1
    rw [Iso.hom_inv_id_assoc]
    exact (f.comm (T.obj (Fin.last n))).symm
  rw [hf]
  infer_instance

end CategoryTheory.FilteredObject

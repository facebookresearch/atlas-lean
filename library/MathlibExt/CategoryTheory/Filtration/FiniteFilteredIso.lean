/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Filtration.FiniteComparison
public import MathlibExt.CategoryTheory.Filtration.ReindexGradedPiece
meta import Lean.Elab.Tactic.Omega

/-!
# An actual filtered isomorphism from finite graded comparison

The finite short-five-lemma comparison earns all original level maps and
the underlying map. Native filtered-object isomorphism construction then
provides their compatible inverse, with the same original coefficient as
forward map. The result is an isomorphism in the filtered-object category.

For an actual finite index restriction, the reindexing grade comparison
retains the original mapped-arrow grades. The criterion applies to that
restricted coefficient, using its actual zero bottom and full top.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits

universe uC vC uI vI

namespace CategoryTheory.FilteredObject

variable {C : Type uC} [Category.{vC} C] [Abelian C] {n : ℕ}

/-- The actual finite graded conditions earn an isomorphism of native filtered objects. -/
theorem isIso_of_zero_bottom_full_top_and_finite_grades
    {F G : FilteredObject C (Fin (n + 1))} (f : F ⟶ G)
    (hF : IsZero (F.filtration.obj 0)) (hG : IsZero (G.filtration.obj 0))
    [IsIso (F.filtration.ι.app (Fin.last n))] [IsIso (G.filtration.ι.app (Fin.last n))]
    (hgrades : ∀ k : Fin n,
      IsIso ((gradedPieceFunctor (adjacentChainArrow (𝟭 (Fin (n + 1))) k)).map f)) :
    IsIso f := by
  let T : Fin (n + 1) ⥤ Fin (n + 1) := 𝟭 (Fin (n + 1))
  haveI : IsIso (F.filtration.ι.app (T.obj (Fin.last n))) := by
    change IsIso (F.filtration.ι.app (Fin.last n))
    infer_instance
  haveI : IsIso (G.filtration.ι.app (T.obj (Fin.last n))) := by
    change IsIso (G.filtration.ι.app (Fin.last n))
    infer_instance
  haveI : IsIso (f.natTrans.app (T.obj 0)) := by
    change IsIso (f.natTrans.app 0)
    exact hF.isIso hG (f.natTrans.app 0)
  haveI : IsIso f.hom := isIso_hom_of_zero_bottom_full_top_and_finite_grades T f hF hG hgrades
  have hlevels (i : Fin (n + 1)) : IsIso (f.natTrans.app i) := by
    change IsIso (f.natTrans.app (T.obj i))
    exact isIso_natTrans_app_of_finite_grades T f hgrades i
  let eLevels (i : Fin (n + 1)) : F.filtration.obj i ≅ G.filtration.obj i := by
    letI := hlevels i
    exact asIso (f.natTrans.app i)
  let e : F ≅ G := FilteredObject.isoMk (asIso f.hom) eLevels (fun i => by
    change f.natTrans.app i ≫ G.filtration.ι.app i = F.filtration.ι.app i ≫ f.hom
    exact f.comm i)
  have he : e.hom = f := by
    apply FilteredObject.hom_ext
    rfl
  rw [← he]
  infer_instance

variable {I : Type uI} [Category.{vI} I]

/-- Original mapped-arrow grades earn the actual filtered isomorphism on a finite restriction. -/
theorem isIso_reindexed_of_zero_bottom_full_top_and_finite_grades
    (T : Fin (n + 1) ⥤ I) {F G : FilteredObject C I} (f : F ⟶ G)
    (hF : IsZero (F.filtration.obj (T.obj 0)))
    (hG : IsZero (G.filtration.obj (T.obj 0)))
    [IsIso (F.filtration.ι.app (T.obj (Fin.last n)))]
    [IsIso (G.filtration.ι.app (T.obj (Fin.last n)))]
    (hgrades : ∀ k : Fin n, IsIso ((gradedPieceFunctor
      (T.map (homOfLE (show k.castSucc ≤ k.succ by
        change k.val ≤ k.val + 1
        exact Nat.le_succ _)))).map f)) :
    IsIso ((reindexFunctor T).map f) := by
  haveI : IsIso (((reindexFunctor T).obj F).filtration.ι.app (Fin.last n)) := by
    change IsIso (F.filtration.ι.app (T.obj (Fin.last n)))
    infer_instance
  haveI : IsIso (((reindexFunctor T).obj G).filtration.ι.app (Fin.last n)) := by
    change IsIso (G.filtration.ι.app (T.obj (Fin.last n)))
    infer_instance
  apply isIso_of_zero_bottom_full_top_and_finite_grades ((reindexFunctor T).map f) hF hG
  intro k
  change IsIso ((gradedPieceFunctor
    (T.map (homOfLE (show k.castSucc ≤ k.succ by
      change k.val ≤ k.val + 1
      exact Nat.le_succ _)))).map f)
  exact hgrades k

end CategoryTheory.FilteredObject

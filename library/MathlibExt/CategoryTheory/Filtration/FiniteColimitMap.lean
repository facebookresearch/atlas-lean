/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import MathlibExt.CategoryTheory.Filtration.ReindexGradedPiece
meta import Lean.Elab.Tactic.Omega

/-!
# The original coefficient on a finite filtered colimit

The native terminal-index cocone is a colimit. An actual full last-step
inclusion identifies it with the cocone of original filtration inclusions
into the underlying object. Its universal coefficient map is the original
underlying filtered map, even when that map is not an isomorphism.

Reindexing along an actual finite chain keeps this same coefficient. No
colimit-preservation assumption, underlying-map Iso or product is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits

universe uC vC uI vI

namespace CategoryTheory.FilteredObject

variable {C : Type uC} [Category.{vC} C] {n : ℕ}

/-- The actual last index is terminal in the native finite-order category. -/
def finiteLastIsTerminal (n : ℕ) : IsTerminal (Fin.last n) :=
  IsTerminal.ofUniqueHom
    (fun i => homOfLE (show i ≤ Fin.last n by
      change i.val ≤ n
      exact Nat.le_of_lt_succ i.isLt))
    (fun _ _ => Subsingleton.elim _ _)

/-- The cocone consists of the original native filtration inclusions. -/
def finiteFilteredCocone (F : FilteredObject C (Fin (n + 1))) :
    Cocone F.filtration.diagram where
  pt := F.X
  ι := F.filtration.ι

/-- A full last step earns the colimit of the original finite filtration diagram. -/
def finiteFilteredCoconeIsColimit (F : FilteredObject C (Fin (n + 1)))
    [IsIso (F.filtration.ι.app (Fin.last n))] : IsColimit (finiteFilteredCocone F) := by
  let t := finiteLastIsTerminal n
  let S := coconeOfDiagramTerminal t F.filtration.diagram
  let lastInclusion : F.filtration.obj (Fin.last n) ⟶ F.X :=
    F.filtration.ι.app (Fin.last n)
  have lastInclusionIsIso : IsIso lastInclusion := by
    change IsIso (F.filtration.ι.app (Fin.last n))
    infer_instance
  let lastIso : F.filtration.obj (Fin.last n) ≅ F.X :=
    @asIso C _ _ _ lastInclusion lastInclusionIsIso
  let e : S ≅ finiteFilteredCocone F :=
    Cocone.ext lastIso (fun i => by
      change F.filtration.diagram.map (t.from i) ≫ lastInclusion = F.filtration.ι.app i
      exact (F.filtration.ι.naturality (t.from i)).trans (Category.comp_id _))
  exact (colimitOfDiagramTerminal t F.filtration.diagram).ofIsoColimit e

/-- Native colimit descent gives the coefficient on the two original underlying objects. -/
def finiteFilteredCoconeMap {F G : FilteredObject C (Fin (n + 1))} (f : F ⟶ G)
    [hF : IsIso (F.filtration.ι.app (Fin.last n))] : F.X ⟶ G.X :=
  (finiteFilteredCoconeIsColimit F).desc
    { pt := G.X
      ι := f.natTrans ≫ G.filtration.ι }

/-- The native universal map keeps the original coefficient and its structure square. -/
theorem finiteFilteredCoconeMap_eq_hom {F G : FilteredObject C (Fin (n + 1))} (f : F ⟶ G)
    [hF : IsIso (F.filtration.ι.app (Fin.last n))] : finiteFilteredCoconeMap f = f.hom := by
  apply (finiteFilteredCoconeIsColimit F).hom_ext
  intro i
  exact ((finiteFilteredCoconeIsColimit F).fac
    ({ pt := G.X, ι := f.natTrans ≫ G.filtration.ι } : Cocone F.filtration.diagram) i).trans
      (f.comm i)

variable {I : Type uI} [Category.{vI} I]

/-- An actual reindexing retains the original full-step property. -/
theorem reindexFunctor_full_last (T : Fin (n + 1) ⥤ I) (F : FilteredObject C I)
    [IsIso (F.filtration.ι.app (T.obj (Fin.last n)))] :
    IsIso (((reindexFunctor T).obj F).filtration.ι.app (Fin.last n)) := by
  change IsIso (F.filtration.ι.app (T.obj (Fin.last n)))
  infer_instance

/-- An actual finite-chain reindexing retains the same original colimit coefficient. -/
theorem finiteFilteredCoconeMap_reindex_eq_hom (T : Fin (n + 1) ⥤ I)
    {F G : FilteredObject C I} (f : F ⟶ G)
    [IsIso (F.filtration.ι.app (T.obj (Fin.last n)))] :
    finiteFilteredCoconeMap ((reindexFunctor T).map f)
      (hF := reindexFunctor_full_last T F) = f.hom := by
  simpa only [reindexFunctor_map_hom] using
    (finiteFilteredCoconeMap_eq_hom ((reindexFunctor T).map f)
      (hF := reindexFunctor_full_last T F))

end CategoryTheory.FilteredObject

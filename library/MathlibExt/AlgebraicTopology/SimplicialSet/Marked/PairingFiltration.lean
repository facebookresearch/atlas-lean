/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.SubcomplexFunctor
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex

/-!
# Original marked filtrations of a regular pairing

The native natural-number rank filtration carries the marking inherited
from the actual target. Its native underlying colimit is always the same
marked colimit, since every target mark lies in some rank stage. If all
target marks lie in the original source, every successor inclusion also
covers the target marks. No critical-horn lifting, marked weak class or
model structure is assumed here.
-/

noncomputable section
universe u
open CategoryTheory Limits Opposite
open scoped Simplicial

namespace SSet.Marked

variable (X : Marked.{u}) (A : X.toSSet.Subcomplex) (P : A.Pairing) [P.IsRegular]

/-- The same actual rank stages retain the original target-inherited marking. -/
def pairingFiltration : ℕ ⥤ Marked.{u} :=
  P.rankFunction.filtration_monotone.functor ⋙ subcomplexFunctor X

/-- The literal original rank-stage inclusions form the marked cocone into the actual target. -/
def pairingFiltrationCocone : Cocone (pairingFiltration X A P) :=
  subcomplexCocone X P.rankFunction.filtration_monotone.functor

/-- The initial marked stage is exactly the original source subcomplex with its inherited marking. -/
def pairingFiltrationIsoBot : (pairingFiltration X A P).obj 0 ≅ comap X A.ι :=
  (subcomplexFunctor X).mapIso (eqToIso P.rankFunction.filtration_bot)

/-- The complete native pairing cocone is a genuine marked colimit: every target mark already
lies in some rank stage, so no mark-coverage hypothesis on the original source is needed. The
case where all target marks lie in the original source is a special case. -/
def pairingFiltrationIsColimit :
    IsColimit (pairingFiltrationCocone X A P) := by
  refine isColimitOfUnderlyingMarking (c := pairingFiltrationCocone X A P)
    P.rankFunction.relativeCellComplex.isColimit ?_
  intro e he
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (e : X.toSSet _⦋1⦌) ∈ (P.rankFunction.filtration j).obj (op ⦋1⦌) := by
    have h : (e : X.toSSet _⦋1⦌) ∈ (⨆ i : ℕ, P.rankFunction.filtration i).obj (op ⦋1⦌) := by
      rw [P.rankFunction.iSup_filtration]; trivial
    rw [Subfunctor.iSup_obj] at h
    exact Set.mem_iUnion.mp h
  exact ⟨j, ⟨e, hj⟩, he, rfl⟩

/-- The original marked source inclusion is the actual natural-rank transfinite composition of
these same stage maps, with no mark-coverage hypothesis on the original source. -/
def pairingFiltrationTransfiniteComposition :
    CategoryTheory.TransfiniteCompositionOfShape ℕ (comapHom X A.ι) where
  F := pairingFiltration X A P
  isoBot := pairingFiltrationIsoBot X A P
  incl := (pairingFiltrationCocone X A P).ι
  isColimit := pairingFiltrationIsColimit X A P
  fac := by
    apply Hom.ext
    change Subcomplex.toSSetFunctor.map (eqToHom P.rankFunction.filtration_bot.symm) ≫
      (P.rankFunction.filtration 0).ι = A.ι
    exact Subcomplex.homOfLE_ι (leOfHom (eqToHom P.rankFunction.filtration_bot.symm))

/-- Every actual successor stage keeps the complete original source marking and covers all later target marks. -/
theorem pairingFiltration_step_markingSurjective
    (hA : ∀ e : X.toSSet _⦋1⦌, e ∈ X.marking → e ∈ A.obj (op ⦋1⦌)) (j : ℕ) :
    MarkingSurjective ((pairingFiltration X A P).map (homOfLE (Nat.le_succ j))) :=
  subcomplexFunctor_map_markingSurjective X _ fun e he =>
    P.rankFunction.le_filtration j (op ⦋1⦌) (hA e he)

end SSet.Marked

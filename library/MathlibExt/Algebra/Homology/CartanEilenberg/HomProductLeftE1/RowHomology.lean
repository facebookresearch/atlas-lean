/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductLeftE1.HomologyPreservation

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v u

namespace HomologicalComplex₂

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {D : Type*} [Category* D] [Abelian D]

/-- The actual homology row along the resolution axis, before its total sign. -/
abbrev resolutionHomologyRow (L : HomologicalComplex₂ D cZ cN) (q : ℤ) :
    ChainComplex D ℕ :=
  ((homologyFunctor D cZ q).mapHomologicalComplex cN).obj L.flip

/-- The actual row map induced by the original bicomplex map. -/
abbrev resolutionHomologyRowMap {L M : HomologicalComplex₂ D cZ cN}
    (f : L ⟶ M) (q : ℤ) : resolutionHomologyRow L q ⟶ resolutionHomologyRow M q :=
  ((homologyFunctor D cZ q).mapHomologicalComplex cN).map
    ((flipFunctor D cZ cN).map f)

/-- Homology in the category of resolution complexes identifies with the individual rows. -/
def resolutionHomologyRowIso (L : HomologicalComplex₂ D cZ cN) (q : ℤ) :
    L.homology q ≅ resolutionHomologyRow L q :=
  flipHomologyEvaluationIso L.flip q

theorem resolutionHomologyRowIso_naturality {L M : HomologicalComplex₂ D cZ cN}
    (f : L ⟶ M) (q : ℤ) :
    homologyMap f q ≫ (resolutionHomologyRowIso M q).hom =
      (resolutionHomologyRowIso L q).hom ≫ resolutionHomologyRowMap f q := by
  apply HomologicalComplex.hom_ext
  intro n
  let E := HomologicalComplex.eval D cN n
  let φ := (shortComplexFunctor (ChainComplex D ℕ) cZ q).map f
  change E.map (ShortComplex.homologyMap φ) ≫ ((M.sc q).mapHomologyIso E).inv =
    ((L.sc q).mapHomologyIso E).inv ≫ ShortComplex.homologyMap (E.mapShortComplex.map φ)
  exact ShortComplex.mapHomologyIso_inv_naturality φ E

end HomologicalComplex₂

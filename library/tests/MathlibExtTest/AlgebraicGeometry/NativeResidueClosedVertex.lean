/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.NativeResidueClosedVertex
import Batteries.Tactic.Lint

/-! # Degree and coefficient tests for the native residue vertex -/

open CategoryTheory
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedIsotropicResidues
open MathlibExt.AlgebraicGeometry.DerivedSourceResidueForms
open WantedExt.AlgebraicGeometry.DerivedSourceFibreWanted

universe u
variable {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q}
    {NC : NegativeCyclicDiagram D.functor (2 : ℤ)} {X : Prestack k}
    {F : GlobalNCModel D 2 NC X} {n : ℤ}

-- The vertex is in form degree n-1, and recovers the cochain before passing to homology.
example (P : ResiduePaths F n) : ∃ v : ClosedForm F (n - 1),
    residueVertexCoefficient F n v = residueNCcochain P :=
  ⟨(native_residue_closed_vertex P).vertex, (native_residue_closed_vertex P).normalized⟩

-- If the normalized edge vanishes, so does the coefficient of the constructed vertex.
example (P : ResiduePaths F n) (h : residueTerm P = 0) :
    residueVertexCoefficient F n (native_residue_closed_vertex P).vertex = 0 := by
  rw [(native_residue_closed_vertex P).normalized]
  let coeff := (DoldKanNormalizedCoefficients.coefficientMap ((ncComplex F)⟦n - 2⟧) 1).hom
  let shift := ((ncComplex F).shiftFunctorObjXIso (n - 2) (-1) (n - 3) (by omega)).hom.hom
  exact (congrArg (shift.comp coeff) h).trans (shift.comp coeff).map_zero

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.NativeResidueClosedVertex
#print axioms native_residue_closed_vertex

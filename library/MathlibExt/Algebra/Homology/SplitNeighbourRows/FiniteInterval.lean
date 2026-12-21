/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Affine
public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Coordinates
public import Mathlib.Tactic

/-!
# An actual finite-interval split-neighbour complex

The middle term has incoming boundary, structural homology and outgoing boundary.
The two endpoint boundary objects are zero. The differential includes the incoming
boundary at the top and projects the outgoing boundary at the bottom.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.NeighbourSplitRows.FiniteInterval

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (V H : C)

/-- The actual three-index downward interval, with both missing neighbours. -/
def shape : ComplexShape (Fin 3) where
  Rel i j := i.val = j.val + 1
  next_eq := by intro i j j' h h'; apply Fin.ext; omega
  prev_eq := by intro i i' j h h'; apply Fin.ext; omega

/-- The two endpoints and three-summand middle term. -/
def term : Fin 3 → C
  | 0 => V
  | 1 => (V ⊞ H) ⊞ V
  | _ => V

/-- The original differential projects at the bottom and includes at the top. -/
def differential : ∀ i j : Fin 3, term V H i ⟶ term V H j
  | 1, 0 => biprod.snd
  | 2, 1 => biprod.inl ≫ biprod.inl
  | _, _ => 0

/-- The actual finite-interval complex uses the original two coordinate maps. -/
def complex : HomologicalComplex C shape where
  X := term V H
  d := differential V H
  shape := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [shape, differential]
  d_comp_d' := by
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [shape, differential, Category.assoc]

/-- The incoming boundary is absent at the top endpoint. -/
def incoming : Fin 3 → C
  | 0 => V
  | 1 => V
  | _ => 0

/-- The structural cycles at the three degrees. -/
def cycles : Fin 3 → C
  | 0 => V
  | 1 => V ⊞ H
  | _ => 0

/-- Only the middle degree has structural homology. -/
def homology : Fin 3 → C
  | 1 => H
  | _ => 0

/-- The outgoing boundary is absent at the bottom endpoint. -/
def outgoing : Fin 3 → C
  | 0 => 0
  | _ => V

/-- The actual incoming boundary inclusion. -/
def boundaryMap : ∀ i : Fin 3, incoming V i ⟶ cycles V H i
  | 0 => 𝟙 V
  | 1 => biprod.inl
  | _ => 0

/-- The structural homology projection. -/
def homologyMap : ∀ i : Fin 3, cycles V H i ⟶ homology H i
  | 0 => 0
  | 1 => biprod.snd
  | _ => 0

/-- The actual cycle inclusion in each original term. -/
def cycleMap : ∀ i : Fin 3, cycles V H i ⟶ term V H i
  | 0 => 𝟙 V
  | 1 => biprod.inl
  | _ => 0

/-- The actual outgoing boundary projection. -/
def outgoingMap : ∀ i : Fin 3, term V H i ⟶ outgoing V i
  | 0 => 0
  | 1 => biprod.snd
  | _ => 𝟙 V

/-- The native boundary rows are short complexes with their original zero composition. -/
lemma boundary_zero (i : Fin 3) : boundaryMap V H i ≫ homologyMap V H i = 0 := by
  fin_cases i <;> simp [boundaryMap, homologyMap]

/-- The native term rows retain their original zero composition. -/
lemma term_zero (i : Fin 3) : cycleMap V H i ≫ outgoingMap V H i = 0 := by
  fin_cases i <;> simp [cycleMap, outgoingMap]

/-- Actual native splittings of the three boundary rows. -/
def boundarySplitting (i : Fin 3) :
    (ShortComplex.mk (boundaryMap V H i) (homologyMap V H i) (boundary_zero V H i)).Splitting := by
  fin_cases i
  · exact ShortComplex.Splitting.ofIsIsoOfIsZero _ (by infer_instance) (isZero_zero C)
  · exact ShortComplex.Splitting.ofHasBinaryBiproduct V H
  · exact ShortComplex.Splitting.ofIsZero _ (isZero_zero C) (isZero_zero C) (isZero_zero C)

/-- Actual native splittings of the three term rows. -/
def termSplitting (i : Fin 3) :
    (ShortComplex.mk (cycleMap V H i) (outgoingMap V H i) (term_zero V H i)).Splitting := by
  fin_cases i
  · exact ShortComplex.Splitting.ofIsIsoOfIsZero _ (by infer_instance) (isZero_zero C)
  · exact ShortComplex.Splitting.ofHasBinaryBiproduct (V ⊞ H) V
  · exact ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero C) (by infer_instance)

/-- Each actual edge identifies the original outgoing and incoming boundary objects. -/
def edgeIso (i j : Fin 3) (h : shape.Rel i j) : outgoing V i ≅ incoming V j :=
  eqToIso (by fin_cases i <;> fin_cases j <;> simp_all [shape, outgoing, incoming])

/-- The two native rows and actual coordinate differential give endpoint-aware data. -/
def rows : NeighbourSplitRows (complex V H) where
  B := incoming V
  Z := cycles V H
  H := homology H
  D := outgoing V
  b := boundaryMap V H
  p := homologyMap V H
  z := cycleMap V H
  q := outgoingMap V H
  bp := boundary_zero V H
  zq := term_zero V H
  boundarySplitting := boundarySplitting V H
  termSplitting := termSplitting V H
  edgeIso := edgeIso V
  differential i j h := by
    fin_cases i <;> fin_cases j <;>
      simp_all [shape, complex, differential, outgoingMap, edgeIso,
        boundaryMap, cycleMap, incoming, outgoing, Category.assoc]
  incomingZero i h := by
    fin_cases i
    · have hr : shape.Rel 1 0 := rfl
      exact False.elim (h (by simpa only [shape.prev_eq' hr] using hr))
    · have hr : shape.Rel 2 1 := rfl
      exact False.elim (h (by simpa only [shape.prev_eq' hr] using hr))
    · exact isZero_zero C
  outgoingZero i h := by
    fin_cases i
    · exact isZero_zero C
    · have hr : shape.Rel 1 0 := rfl
      exact False.elim (h (by simpa only [shape.next_eq' hr] using hr))
    · have hr : shape.Rel 2 1 := rfl
      exact False.elim (h (by simpa only [shape.next_eq' hr] using hr))

/-- The finite-interval projection is the original middle homology coordinate. -/
lemma projection_middle :
    (rows V H).projection.f 1 = biprod.fst ≫ biprod.snd := rfl

/-- The finite-interval section is the original middle homology inclusion. -/
lemma section_middle :
    (rows V H).section.f 1 = biprod.inr ≫ biprod.inl := rfl

/-- Both endpoint homology objects are genuinely zero objects. -/
lemma endpoint_homology_zero :
    IsZero ((rows V H).H 0) ∧ IsZero ((rows V H).H 2) :=
  ⟨isZero_zero C, isZero_zero C⟩

/-- The middle structural homology object is the originally chosen H. -/
lemma middle_homology : (rows V H).H 1 = H := rfl

/-- The actual finite interval has a native homotopy equivalence to its middle graded model. -/
def modelEquiv :
    HomotopyEquiv (complex V H) ((zeroDifferentialFunctor shape).obj (homology H)) :=
  (rows V H).homotopyEquiv

/-- A boundary splitting change at the middle degree retains the actual projector. -/
lemma middle_affine_projection (a : H ⟶ V) :
    ((rows V H).changeBoundary (fun i => by
      fin_cases i
      · exact 0
      · exact a
      · exact 0)).projection = (rows V H).projection :=
  (rows V H).changeBoundary_projection _

end HomologicalComplex.NeighbourSplitRows.FiniteInterval

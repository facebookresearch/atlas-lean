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

universe u v w

namespace HomologicalComplex.NeighbourSplitRows.FiniteInterval

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (V H : C)

/-- The actual three-index downward interval, with both missing neighbours. -/
def shape : ComplexShape (Fin 3) where
  Rel i j := i.val = j.val + 1
  next_eq := by intro i j j' h h'; apply Fin.ext; omega
  prev_eq := by intro i i' j h h'; apply Fin.ext; omega

/-- Build a dependent family on the three interval degrees from its values at `0`, `1`, and `2`. -/
def onDegree {motive : Fin 3 → Sort w}
    (atZero : motive 0) (atOne : motive 1) (atTwo : motive 2) : ∀ i, motive i :=
  @Fin.cases 2 motive atZero
    (@Fin.cases 1 (fun i => motive i.succ) atOne
      (@Fin.cases 0 (fun i => motive i.succ.succ) atTwo (fun i => i.elim0)))

private lemma edge_indices {i j : Fin 3} (h : shape.Rel i j) :
    (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by
  change i.val = j.val + 1 at h
  have hi := i.isLt
  have hj := j.isLt
  by_cases hz : j.val = 0
  · exact Or.inl ⟨Fin.ext (show i.val = 1 from by omega), Fin.ext hz⟩
  · exact Or.inr ⟨Fin.ext (show i.val = 2 from by omega),
      Fin.ext (show j.val = 1 from by omega)⟩

/-- The two endpoints and three-summand middle term. -/
def term : Fin 3 → C :=
  onDegree (motive := fun _ => C) V ((V ⊞ H) ⊞ V) V

/-- The original differential projects at the bottom and includes at the top. -/
def differential : ∀ i j : Fin 3, term V H i ⟶ term V H j :=
  onDegree (motive := fun i => ∀ j : Fin 3, term V H i ⟶ term V H j)
    (fun _ => 0)
    (onDegree (motive := fun j => term V H 1 ⟶ term V H j)
      (biprod.snd : (V ⊞ H) ⊞ V ⟶ V) 0 0)
    (onDegree (motive := fun j => term V H 2 ⟶ term V H j)
      0 ((biprod.inl : V ⟶ V ⊞ H) ≫ (biprod.inl : V ⊞ H ⟶ (V ⊞ H) ⊞ V)) 0)

private lemma differential_shape (i j : Fin 3) (h : ¬shape.Rel i j) :
    differential V H i j = 0 := by
  refine onDegree (motive := fun k => ¬shape.Rel k j → differential V H k j = 0)
    (fun _ => rfl) ?_ ?_ i h
  · exact onDegree (motive := fun k => ¬shape.Rel 1 k → differential V H 1 k = 0)
      (fun hn => (hn (show shape.Rel 1 0 from rfl)).elim)
      (fun _ => rfl) (fun _ => rfl) j
  · exact onDegree (motive := fun k => ¬shape.Rel 2 k → differential V H 2 k = 0)
      (fun _ => rfl)
      (fun hn => (hn (show shape.Rel 2 1 from rfl)).elim)
      (fun _ => rfl) j

private lemma differential_comp (i j k : Fin 3) (hij : shape.Rel i j) (hjk : shape.Rel j k) :
    differential V H i j ≫ differential V H j k = 0 := by
  rcases edge_indices hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change (0 : Nat) = k.val + 1 at hjk
    omega
  · have hk : k = 0 := Fin.ext (by
      change k.val = 0
      change (1 : Nat) = k.val + 1 at hjk
      omega)
    subst k
    change ((biprod.inl : V ⟶ V ⊞ H) ≫
      (biprod.inl : V ⊞ H ⟶ (V ⊞ H) ⊞ V)) ≫
      (biprod.snd : (V ⊞ H) ⊞ V ⟶ V) = 0
    rw [Category.assoc, biprod.inl_snd, Limits.comp_zero]

/-- The actual finite-interval complex uses the original two coordinate maps. -/
def complex : HomologicalComplex C shape where
  X := term V H
  d := differential V H
  shape := by exact differential_shape V H
  d_comp_d' := by exact differential_comp V H

/-- The incoming boundary is absent at the top endpoint. -/
def incoming : Fin 3 → C :=
  onDegree (motive := fun _ => C) V V 0

/-- The structural cycles at the three degrees. -/
def cycles : Fin 3 → C :=
  onDegree (motive := fun _ => C) V (V ⊞ H) 0

/-- Only the middle degree has structural homology. -/
def homology : Fin 3 → C :=
  onDegree (motive := fun _ => C) 0 H 0

/-- The outgoing boundary is absent at the bottom endpoint. -/
def outgoing : Fin 3 → C :=
  onDegree (motive := fun _ => C) 0 V V

/-- The actual incoming boundary inclusion. -/
def boundaryMap : ∀ i : Fin 3, incoming V i ⟶ cycles V H i :=
  onDegree (motive := fun i => incoming V i ⟶ cycles V H i)
    (𝟙 V) (biprod.inl : V ⟶ V ⊞ H) 0

/-- The structural homology projection. -/
def homologyMap : ∀ i : Fin 3, cycles V H i ⟶ homology H i :=
  onDegree (motive := fun i => cycles V H i ⟶ homology H i)
    0 (biprod.snd : V ⊞ H ⟶ H) 0

/-- The actual cycle inclusion in each original term. -/
def cycleMap : ∀ i : Fin 3, cycles V H i ⟶ term V H i :=
  onDegree (motive := fun i => cycles V H i ⟶ term V H i)
    (𝟙 V) (biprod.inl : V ⊞ H ⟶ (V ⊞ H) ⊞ V) 0

/-- The actual outgoing boundary projection. -/
def outgoingMap : ∀ i : Fin 3, term V H i ⟶ outgoing V i :=
  onDegree (motive := fun i => term V H i ⟶ outgoing V i)
    0 (biprod.snd : (V ⊞ H) ⊞ V ⟶ V) (𝟙 V)

/-- The native boundary rows are short complexes with their original zero composition. -/
lemma boundary_zero (i : Fin 3) : boundaryMap V H i ≫ homologyMap V H i = 0 := by
  refine onDegree (motive := fun j => boundaryMap V H j ≫ homologyMap V H j = 0)
    ?_ ?_ ?_ i
  · change 𝟙 V ≫ (0 : V ⟶ (0 : C)) = 0
    exact Limits.comp_zero
  · change (biprod.inl : V ⟶ V ⊞ H) ≫ (biprod.snd : V ⊞ H ⟶ H) = 0
    exact biprod.inl_snd
  · change (0 : (0 : C) ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ (0 : C)) = 0
    exact Limits.comp_zero

/-- The native term rows retain their original zero composition. -/
lemma term_zero (i : Fin 3) : cycleMap V H i ≫ outgoingMap V H i = 0 := by
  refine onDegree (motive := fun j => cycleMap V H j ≫ outgoingMap V H j = 0)
    ?_ ?_ ?_ i
  · change 𝟙 V ≫ (0 : V ⟶ (0 : C)) = 0
    exact Limits.comp_zero
  · change (biprod.inl : V ⊞ H ⟶ (V ⊞ H) ⊞ V) ≫
      (biprod.snd : (V ⊞ H) ⊞ V ⟶ V) = 0
    exact biprod.inl_snd
  · change (0 : (0 : C) ⟶ V) ≫ 𝟙 V = 0
    exact Limits.zero_comp

/-- Actual native splittings of the three boundary rows. -/
def boundarySplitting (i : Fin 3) :
    (ShortComplex.mk (boundaryMap V H i) (homologyMap V H i) (boundary_zero V H i)).Splitting := by
  refine onDegree (motive := fun j =>
    (ShortComplex.mk (boundaryMap V H j) (homologyMap V H j) (boundary_zero V H j)).Splitting)
    ?_ (ShortComplex.Splitting.ofHasBinaryBiproduct V H) ?_ i
  · refine ShortComplex.Splitting.ofIsIsoOfIsZero _ ?_ (Limits.isZero_zero C)
    change IsIso (𝟙 V)
    infer_instance
  · exact ShortComplex.Splitting.ofIsZero _
      (Limits.isZero_zero C) (Limits.isZero_zero C) (Limits.isZero_zero C)

/-- Actual native splittings of the three term rows. -/
def termSplitting (i : Fin 3) :
    (ShortComplex.mk (cycleMap V H i) (outgoingMap V H i) (term_zero V H i)).Splitting := by
  refine onDegree (motive := fun j =>
    (ShortComplex.mk (cycleMap V H j) (outgoingMap V H j) (term_zero V H j)).Splitting)
    ?_ (ShortComplex.Splitting.ofHasBinaryBiproduct (V ⊞ H) V) ?_ i
  · refine ShortComplex.Splitting.ofIsIsoOfIsZero _ ?_ (Limits.isZero_zero C)
    change IsIso (𝟙 V)
    infer_instance
  · refine ShortComplex.Splitting.ofIsZeroOfIsIso _ (Limits.isZero_zero C) ?_
    change IsIso (𝟙 V)
    infer_instance

/-- Each actual edge identifies the original outgoing and incoming boundary objects. -/
def edgeIso (i j : Fin 3) (h : shape.Rel i j) : outgoing V i ≅ incoming V j :=
  eqToIso (by
    rcases edge_indices h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)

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
    rcases edge_indices h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (biprod.snd : (V ⊞ H) ⊞ V ⟶ V) =
        (biprod.snd : (V ⊞ H) ⊞ V ⟶ V) ≫ 𝟙 V ≫ 𝟙 V ≫ 𝟙 V
      simp only [Category.comp_id]
    · change (biprod.inl : V ⟶ V ⊞ H) ≫ (biprod.inl : V ⊞ H ⟶ (V ⊞ H) ⊞ V) =
        𝟙 V ≫ 𝟙 V ≫ (biprod.inl : V ⟶ V ⊞ H) ≫
          (biprod.inl : V ⊞ H ⟶ (V ⊞ H) ⊞ V)
      simp only [Category.id_comp]
  incomingZero i h := by
    fin_cases i
    · have hr : shape.Rel 1 0 := rfl
      change ¬shape.Rel (shape.prev 0) 0 at h
      rw [shape.prev_eq' hr] at h
      exact False.elim (h hr)
    · have hr : shape.Rel 2 1 := rfl
      change ¬shape.Rel (shape.prev 1) 1 at h
      rw [shape.prev_eq' hr] at h
      exact False.elim (h hr)
    · exact Limits.isZero_zero C
  outgoingZero i h := by
    fin_cases i
    · exact Limits.isZero_zero C
    · have hr : shape.Rel 1 0 := rfl
      change ¬shape.Rel 1 (shape.next 1) at h
      rw [shape.next_eq' hr] at h
      exact False.elim (h hr)
    · have hr : shape.Rel 2 1 := rfl
      change ¬shape.Rel 2 (shape.next 2) at h
      rw [shape.next_eq' hr] at h
      exact False.elim (h hr)

/-- The finite-interval projection is the original middle homology coordinate. -/
lemma projection_middle :
    (rows V H).projection.f 1 = biprod.fst ≫ biprod.snd := rfl

/-- The finite-interval section is the original middle homology inclusion. -/
lemma section_middle :
    (rows V H).section.f 1 = biprod.inr ≫ biprod.inl := rfl

/-- Both endpoint homology objects are genuinely zero objects. -/
lemma endpoint_homology_zero :
    IsZero ((rows V H).H 0) ∧ IsZero ((rows V H).H 2) :=
  ⟨Limits.isZero_zero C, Limits.isZero_zero C⟩

/-- The middle structural homology object is the originally chosen H. -/
lemma middle_homology : (rows V H).H 1 = H := rfl

/-- The actual finite interval has a native homotopy equivalence to its middle graded model. -/
def modelEquiv :
    HomotopyEquiv (complex V H) ((zeroDifferentialFunctor shape).obj (homology H)) :=
  (rows V H).homotopyEquiv

/-- A boundary splitting change at the middle degree retains the actual projector. -/
lemma middle_affine_projection (a : H ⟶ V) :
    ((rows V H).changeBoundary
      (onDegree (motive := fun i => homology H i ⟶ incoming V i) 0 a 0)).projection =
        (rows V H).projection :=
  (rows V H).changeBoundary_projection _

end HomologicalComplex.NeighbourSplitRows.FiniteInterval

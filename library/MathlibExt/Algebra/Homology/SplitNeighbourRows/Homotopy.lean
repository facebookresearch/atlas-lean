/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Projectors
public import MathlibExt.Algebra.Homology.HomologicalComplex.Splitting

/-!
# Endpoint-aware native split-neighbour homotopy

The incoming and outgoing contractions use the inverse edge identification. The two
native splitting equations cancel the original differential. If a neighbour is missing,
the corresponding boundary object is zero and contributes the zero endomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  (R : NeighbourSplitRows K)

/-- The incoming homotopy component uses the two retractions, inverse edge identification
and outgoing section. Non-edges contribute zero. -/
def component (i j : ι) : K.X i ⟶ K.X j := by
  classical
  exact if h : c.Rel j i then
    (R.termSplitting i).r ≫ (R.boundarySplitting i).r ≫
      (R.edgeIso j i h).inv ≫ (R.termSplitting j).s
  else 0

/-- The explicit component on an actual edge. -/
lemma component_edge (i j : ι) (h : c.Rel i j) :
    R.component j i = (R.termSplitting j).r ≫ (R.boundarySplitting j).r ≫
      (R.edgeIso i j h).inv ≫ (R.termSplitting i).s := by
  classical
  simp only [component, dif_pos h]

/-- A non-edge has a zero homotopy component. -/
lemma component_zero (i j : ι) (h : ¬ c.Rel j i) : R.component i j = 0 := by
  classical
  simp only [component, dif_neg h]

/-- The actual split-neighbour contraction is a generalized inverse of each original differential. -/
lemma differential_component_differential (i j : ι) :
    K.d i j ≫ R.component j i ≫ K.d i j = K.d i j := by
  by_cases h : c.Rel i j
  · rw [R.component_edge i j h]
    simp only [R.differential i j h, Category.assoc,
      (R.termSplitting j).f_r_assoc, (R.boundarySplitting j).f_r_assoc,
      Iso.hom_inv_id_assoc, (R.termSplitting i).s_g_assoc]
  · simp only [K.shape i j h, zero_comp, comp_zero]

/-- Convert the actual row data to the existing generalized-inverse splitting of the complex. -/
def toSplitting : HomologicalComplex.Splitting K where
  hom := R.component
  zero := R.component_zero
  d_h_d := R.differential_component_differential

/-- The existing complex splitting retains the original split-neighbour contraction. -/
@[simp] lemma toSplitting_hom (i j : ι) :
    R.toSplitting.hom i j = R.component i j := rfl

/-- The original outgoing differential followed by the contraction is the outgoing projector.
This includes the zero contribution at a missing successor. -/
lemma dNext_component (i : ι) : dNext i R.component = R.outgoingProjector i := by
  classical
  by_cases h : c.Rel i (c.next i)
  · change K.d i (c.next i) ≫ R.component (c.next i) i =
      R.q i ≫ (R.termSplitting i).s
    rw [R.component_edge i (c.next i) h, R.differential i (c.next i) h]
    simp only [Category.assoc, (R.termSplitting (c.next i)).f_r_assoc,
      (R.boundarySplitting (c.next i)).f_r_assoc, Iso.hom_inv_id_assoc]
  · rw [dNext_eq_zero _ i h, R.outgoingProjector_zero_of_missing i h]

/-- The incoming contraction followed by the original differential is the incoming projector.
This includes the zero contribution at a missing predecessor. -/
lemma prevD_component (i : ι) : prevD i R.component = R.incomingProjector i := by
  classical
  by_cases h : c.Rel (c.prev i) i
  · change R.component i (c.prev i) ≫ K.d (c.prev i) i =
      (R.termSplitting i).r ≫ (R.boundarySplitting i).r ≫ R.b i ≫ R.z i
    rw [R.component_edge (c.prev i) i h, R.differential (c.prev i) i h]
    simp only [Category.assoc, (R.termSplitting (c.prev i)).s_g_assoc,
      Iso.inv_hom_id_assoc]
  · rw [prevD_eq_zero _ i h, R.incomingProjector_zero_of_missing i h]

/-- The native component equation decomposes the identity into incoming, homology and
outgoing projectors, including both endpoints. -/
lemma component_equation (i : ι) :
    𝟙 (K.X i) = dNext i R.component + prevD i R.component +
      (R.projection ≫ R.section).f i := by
  rw [R.dNext_component, R.prevD_component, R.projection_section_f]
  simpa only [add_assoc, add_comm, add_left_comm] using (R.projector_decomposition i).symm

/-- The constructed endpoint-aware components give a native homotopy from the identity
to the original structural homology projector. -/
def homotopyIdProjector : Homotopy (𝟙 K) (R.projection ≫ R.section) where
  hom := R.component
  zero := R.component_zero
  comm := R.component_equation

/-- The actual projection and section form a native homotopy equivalence. The result
requires neither an abelian category nor chosen homology objects. -/
def homotopyEquiv : HomotopyEquiv K ((zeroDifferentialFunctor c).obj R.H) where
  hom := R.projection
  inv := R.section
  homotopyHomInvId := R.homotopyIdProjector.symm
  homotopyInvHomId := Homotopy.ofEq R.section_projection

/-- The forward map of the native homotopy equivalence is the actual projection. -/
@[simp] lemma homotopyEquiv_hom : R.homotopyEquiv.hom = R.projection := rfl

/-- The inverse map of the native homotopy equivalence is the actual section. -/
@[simp] lemma homotopyEquiv_inv : R.homotopyEquiv.inv = R.section := rfl

/-- A complex with zero structural homology has identity homotopic to zero. The original
contracting components are retained rather than an assumed contraction. -/
def contractibleOfZeroHomology (hH : ∀ i, IsZero (R.H i)) : Homotopy (𝟙 K) 0 := by
  have hp : R.projection = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    exact (hH i).eq_of_tgt _ _
  exact R.homotopyIdProjector.trans (Homotopy.ofEq (by rw [hp, zero_comp]))

/-- The contraction from zero structural homology has the original incoming/outgoing
homotopy components. -/
lemma contractibleOfZeroHomology_hom (hH : ∀ i, IsZero (R.H i)) (i j : ι) :
    (R.contractibleOfZeroHomology hH).hom i j = R.component i j := by
  simp only [contractibleOfZeroHomology, homotopyIdProjector, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Pi.add_apply, Pi.zero_apply, add_zero]

end HomologicalComplex.NeighbourSplitRows

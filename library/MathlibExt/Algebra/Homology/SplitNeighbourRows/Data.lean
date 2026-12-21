/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import MathlibExt.Algebra.Homology.SplitCycleRowHomotopyModel

/-!
# Split neighbours in an arbitrary complex shape

Incoming and outgoing boundary objects are kept separate. An actual edge identifies its
outgoing boundary with the next incoming boundary. At a missing edge the corresponding
boundary object is zero. The two adjacent rows are supplied with native splittings.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}

/-- Two native split rows at each degree, joined along the actual edges of the shape.

The displayed factorization is the original differential. Endpoint hypotheses describe
boundary objects, rather than a model equivalence or a homology conclusion. -/
structure NeighbourSplitRows (K : HomologicalComplex C c) where
  /-- The incoming boundary object at each original degree. -/
  B : ι → C
  /-- The cycle object supplied by the first and second split rows. -/
  Z : ι → C
  /-- The structural homology object supplied by the boundary row. -/
  H : ι → C
  /-- The outgoing boundary object at each original degree. -/
  D : ι → C
  /-- The original boundary inclusion in the supplied cycle object. -/
  b : ∀ i, B i ⟶ Z i
  /-- The original projection from supplied cycles to structural homology. -/
  p : ∀ i, Z i ⟶ H i
  /-- The original inclusion of the supplied cycle object in the complex. -/
  z : ∀ i, Z i ⟶ K.X i
  /-- The original outgoing boundary projection from the complex. -/
  q : ∀ i, K.X i ⟶ D i
  /-- The boundary row has zero original adjacent composite. -/
  bp : ∀ i, b i ≫ p i = 0
  /-- The term row has zero original adjacent composite. -/
  zq : ∀ i, z i ≫ q i = 0
  /-- A native splitting of the actual boundary row. -/
  boundarySplitting : ∀ i, (ShortComplex.mk (b i) (p i) (bp i)).Splitting
  /-- A native splitting of the actual term row. -/
  termSplitting : ∀ i, (ShortComplex.mk (z i) (q i) (zq i)).Splitting
  /-- An actual shape edge identifies its outgoing and incoming boundary objects. -/
  edgeIso : ∀ i j, c.Rel i j → CategoryTheory.Iso (D i) (B j)
  /-- The original differential factors through the two boundary maps on each edge. -/
  differential : ∀ i j (h : c.Rel i j),
    K.d i j = q i ≫ (edgeIso i j h).hom ≫ b j ≫ z j
  /-- A missing incoming edge has a zero incoming boundary object. -/
  incomingZero : ∀ i, ¬ c.Rel (c.prev i) i → IsZero (B i)
  /-- A missing outgoing edge has a zero outgoing boundary object. -/
  outgoingZero : ∀ i, ¬ c.Rel i (c.next i) → IsZero (D i)

namespace NeighbourSplitRows

variable {K : HomologicalComplex C c} (R : NeighbourSplitRows K)

/-- The boundary inclusion is monic because its native split row has a retraction. -/
instance boundary_mono (i : ι) : Mono (R.b i) :=
  (R.boundarySplitting i).mono_f

/-- The structural homology projection is epic through its native section. -/
instance projection_epi (i : ι) : Epi (R.p i) :=
  (R.boundarySplitting i).epi_g

/-- The structural cycle inclusion is monic through the second native split row. -/
instance cycles_mono (i : ι) : Mono (R.z i) :=
  (R.termSplitting i).mono_f

/-- The outgoing boundary projection is epic through its native section. -/
instance outgoing_epi (i : ι) : Epi (R.q i) :=
  (R.termSplitting i).epi_g

/-- At an absent incoming edge, its boundary inclusion is zero. -/
lemma boundary_zero_of_missing (i : ι) (h : ¬ c.Rel (c.prev i) i) : R.b i = 0 :=
  (R.incomingZero i h).eq_of_src _ _

/-- At an absent outgoing edge, its boundary projection is zero. -/
lemma outgoing_zero_of_missing (i : ι) (h : ¬ c.Rel i (c.next i)) : R.q i = 0 :=
  (R.outgoingZero i h).eq_of_tgt _ _

/-- The incoming boundary projector on the original term. -/
def incomingProjector (i : ι) : K.X i ⟶ K.X i :=
  (R.termSplitting i).r ≫ (R.boundarySplitting i).r ≫ R.b i ≫ R.z i

/-- The structural homology projector on the original term. -/
def homologyProjector (i : ι) : K.X i ⟶ K.X i :=
  (R.termSplitting i).r ≫ R.p i ≫ (R.boundarySplitting i).s ≫ R.z i

/-- The outgoing boundary projector on the original term. -/
def outgoingProjector (i : ι) : K.X i ⟶ K.X i :=
  R.q i ≫ (R.termSplitting i).s

/-- The incoming projector vanishes at a missing predecessor. -/
lemma incomingProjector_zero_of_missing (i : ι) (h : ¬ c.Rel (c.prev i) i) :
    R.incomingProjector i = 0 := by
  simp only [incomingProjector, R.boundary_zero_of_missing i h, zero_comp, comp_zero]

/-- The outgoing projector vanishes at a missing successor. -/
lemma outgoingProjector_zero_of_missing (i : ι) (h : ¬ c.Rel i (c.next i)) :
    R.outgoingProjector i = 0 := by
  change R.q i ≫ (R.termSplitting i).s = 0
  exact (congrArg (fun q : K.X i ⟶ R.D i => q ≫ (R.termSplitting i).s)
    (R.outgoing_zero_of_missing i h)).trans (zero_comp _)

/-- The existing two-row splitting identity decomposes the original term into three projectors. -/
lemma projector_decomposition (i : ι) :
    R.incomingProjector i + R.homologyProjector i + R.outgoingProjector i = 𝟙 (K.X i) := by
  simpa only [incomingProjector, homologyProjector, outgoingProjector] using
    CategoryTheory.ShortComplex.nestedSplittingIdentity
      (R.boundarySplitting i) (R.termSplitting i)

end NeighbourSplitRows
end HomologicalComplex

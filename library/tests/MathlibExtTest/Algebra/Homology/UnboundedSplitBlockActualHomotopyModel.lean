/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.UnboundedSplitContractingIntegerBlock

/-!
# The actual unbounded retained-coordinate homotopy model

The original four-coordinate integer complex and its two-coordinate retained
complex are related by the concrete projection and inclusion in every degree.
The negative reverse map gives the native chain homotopy from their retained
projector to the identity. These data construct an actual HomotopyEquiv.

The homology Iso used below is the existing native Iso of a mapped homotopy
equivalence, after an arbitrary additive coefficient. No coefficient exactness,
mapped projectivity, chosen homology comparison or expected model is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category HomologicalComplex

/-- The original projection in every integer degree is an actual cochain map.
Its chain equation is the proved zero composite of the original differential
and projection; both retained integer coordinates remain unchanged. -/
def projectionMap : fullComplex ⟶ retainedComplex where
  f _ := projection
  comm' i j hij := by
    have hj : j = i + 1 := hij.symm
    subst j
    simpa only [fullComplex, retainedComplex, CochainComplex.of_d, Limits.comp_zero]
      using differential_projection.symm

/-- The original retained inclusion in every integer degree is an actual
cochain map. Its chain equation uses the concrete inclusion/differential
composite, rather than an asserted equivalence or zero source complex. -/
def inclusionMap : retainedComplex ⟶ fullComplex where
  f _ := inclusion
  comm' i j hij := by
    have hj : j = i + 1 := hij.symm
    subst j
    simpa only [fullComplex, retainedComplex, CochainComplex.of_d, Limits.zero_comp]
      using inclusion_differential

/-- The original projection followed by inclusion has the explicit negative
reverse homotopy to the identity. Its native equation `f = dh + hd + g` is the
proved integer-coordinate contraction identity at every unbounded degree. -/
def retainedProjectorHomotopy : Homotopy (projectionMap ≫ inclusionMap) (𝟙 fullComplex) where
  hom i j := if j + 1 = i then negativeReverse else 0
  zero i j hij := by
    change ¬ (j + 1 = i) at hij
    simp only [if_neg hij]
  comm i := by
    have hp : i - 1 + 1 = i := by omega
    have hdPrev : fullComplex.d (i - 1) i = differential := by
      change CochainComplex.of.d (fun _ : ℤ => fullModule) (fun _ => differential)
        (i - 1) i = differential
      simpa only [hp] using
        (CochainComplex.of_d (fun _ : ℤ => fullModule) (fun _ => differential) (i - 1))
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from by dsimp; omega)]
    simpa only [projectionMap, inclusionMap, hdPrev, fullComplex, CochainComplex.of_d,
      HomologicalComplex.comp_f, HomologicalComplex.id_f, if_pos (by omega : i + 1 = i + 1),
      if_pos hp] using original_contraction_identity

/-- The original retained-model inclusion followed by projection is exactly
the identity cochain map, in every integer degree. This is the concrete section
law and does not depend on a chosen homology equivalence or coefficient. -/
@[reassoc]
theorem inclusionMap_projectionMap : inclusionMap ≫ projectionMap = 𝟙 retainedComplex := by
  ext i
  exact inclusion_projection

/-- The original unbounded four-coordinate complex has an actual native
homotopy equivalence to its two-coordinate retained model. All maps and the
negative reverse homotopy are the concrete integer data constructed above;
no model, homotopy or equivalence outcome is supplied as a premise. -/
def actualRetainedModel : HomotopyEquiv fullComplex retainedComplex where
  hom := projectionMap
  inv := inclusionMap
  homotopyHomInvId := retainedProjectorHomotopy
  homotopyInvHomId := Homotopy.ofEq inclusionMap_projectionMap

section ArbitraryCoefficient

variable {D : Type*} [Category* D] [Preadditive D] (F : V ⥤ D) [F.Additive]
  (i : ℤ)
  [((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).HasHomology i]
  [((F.mapHomologicalComplex (.up ℤ)).obj retainedComplex).HasHomology i]

/-- An arbitrary additive coefficient maps the actual unbounded retained
model to a native homotopy equivalence. Its native image-homology Iso reads the
original projection map; no preservation of original homology, exactness or
projectivity of any coefficient-image term is assumed. -/
theorem arbitrary_coefficient_projection_reader :
    ((F.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).hom =
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map projectionMap) i := rfl

/-- The original retained inclusion is the inverse native image-homology
reader after any additive coefficient. It is earned from the concrete original
chain homotopies, with local image-homology objects and no expected inverse Iso. -/
theorem arbitrary_coefficient_inclusion_reader :
    ((F.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).inv =
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map inclusionMap) i := rfl

end ArbitraryCoefficient

end MathlibExtTest.UnboundedSplitContractingIntegerBlock

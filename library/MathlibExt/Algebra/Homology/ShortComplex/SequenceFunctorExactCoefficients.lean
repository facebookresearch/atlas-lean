/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SequenceFunctorComplexShortExact
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaExactChartTransport

/-!
# Exact coefficients on actual assembled comparison complexes

For an additive L:C→ShortComplex D whose actual object values are short exact,
its native assembled complex sequence remains short exact after an actual
additive exact E:D→V. Exact coefficient/source transformations give genuine
morphisms of these original mapped complex sequences. Native homology δ
naturality applies to these morphisms, while native derived triangle maps
retain the full shift comparison in exact derived transport.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD uV vV uI tD tV

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {V : Type uV} [Category.{vV} V] [Abelian V]
  {ι : Type uI} (c : ComplexShape ι)
  (L : C ⥤ ShortComplex D) [L.Additive]
  (hL : ∀ Z : C, (L.obj Z).ShortExact)
  (E G : D ⥤ V) [E.Additive] [G.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **An exact coefficient functor preserves the actual assembled short exact sequence.**
For additive L with genuine objectwise hL, arbitrary K:HomologicalComplex C c,
and actual additive exact E:D→V, map the earned complex SES through the
native E.mapHomologicalComplex c. Native finite-limit/colimit preservation
makes its original mapped sequence short exact, for every shape c.

Source: derived here.
-/
theorem sequenceFunctorComplex_map_exact (K : HomologicalComplex C c) :
    ((sequenceFunctorComplex c L K).map (E.mapHomologicalComplex c)).ShortExact :=
  (sequenceFunctorComplex_shortExact c L hL K).map_of_exact (E.mapHomologicalComplex c)

/-- **A source complex map and exact coefficient transformation give a genuine sequence map.**
For f:K→K' and τ:E→G, first map the original assembled sequence morphism
under E.mapHomologicalComplex, then use the native τ transformation at K'.
The result is an actual morphism between the two mapped original short exact
complex sequences, not a supplied connecting-map square.

Source: derived here.
-/
def sequenceFunctorComplexCoefficientMap {K K' : HomologicalComplex C c}
    (f : K ⟶ K') (τ : E ⟶ G) :
    (sequenceFunctorComplex c L K).map (E.mapHomologicalComplex c) ⟶
      (sequenceFunctorComplex c L K').map (G.mapHomologicalComplex c) :=
  (E.mapHomologicalComplex c).mapShortComplex.map (sequenceFunctorComplexMap c L f) ≫
    (sequenceFunctorComplex c L K').mapNatTrans (τ.mapHomologicalComplex c)

/-- **The actual source/coefficient routes commute on the mapped complex sequence.**
For the same f and τ, applying the coefficient transformation at K before
mapping f under G equals the source-first sequenceFunctorComplexCoefficientMap.
This is native coefficient naturality on the original three component complexes.

Source: derived here.
-/
theorem sequenceFunctorComplexCoefficientMap_interchange
    {K K' : HomologicalComplex C c} (f : K ⟶ K') (τ : E ⟶ G) :
    sequenceFunctorComplexCoefficientMap c L E G f τ =
      (sequenceFunctorComplex c L K).mapNatTrans (τ.mapHomologicalComplex c) ≫
        (G.mapHomologicalComplex c).mapShortComplex.map
          (sequenceFunctorComplexMap c L f) := by
  exact exactSourceCoefficientInterchange (sequenceFunctorComplexMap c L f)
    (τ.mapHomologicalComplex c)

/-- **Native homology δ is jointly natural in the source and exact coefficient maps.**
For genuine hL, actual f:K→K',τ:E→G and hij:c.Rel i j, use the actual
mapped complex SES earned above. Native homology δ intertwines the first
and third components of sequenceFunctorComplexCoefficientMap. The relation
hij fixes the target degree and retains the native homology sign convention.

Source: derived here.
-/
theorem sequenceFunctorComplexCoefficient_delta_naturality
    {K K' : HomologicalComplex C c} (f : K ⟶ K') (τ : E ⟶ G)
    (i j : ι) (hij : c.Rel i j) :
    (sequenceFunctorComplex_map_exact c L hL E K).δ i j hij ≫
        HomologicalComplex.homologyMap
          (sequenceFunctorComplexCoefficientMap c L E G f τ).τ₁ j =
      HomologicalComplex.homologyMap
          (sequenceFunctorComplexCoefficientMap c L E G f τ).τ₃ i ≫
        (sequenceFunctorComplex_map_exact c L hL G K').δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (sequenceFunctorComplexCoefficientMap c L E G f τ)
    (sequenceFunctorComplex_map_exact c L hL E K)
    (sequenceFunctorComplex_map_exact c L hL G K') i j hij

section CochainDerivedTransport

variable [HasDerivedCategory.{tD} D] [HasDerivedCategory.{tV} V]
  (K : CochainComplex C ℤ)

/-- **The native derived map of the assembled cochain δ keeps its exact shift comparison.**
For actual cochain K and exact additive E:D→V, write S for the original
assembled comparison SES. The literal native formula transports triangleOfSESδ S
through E.mapDerivedCategory, factors through the original mapped S, and ends
with commShiftIso(1).inv. No Homology-preserves-kernels claim is needed.

Source: derived here.
-/
theorem sequenceFunctorCochain_triangleDelta_map_exact :
    E.mapDerivedCategory.map
        (DerivedCategory.triangleOfSESδ
          (sequenceFunctorComplex_shortExact (.up ℤ) L hL K)) =
      (E.mapDerivedCategoryFactors.hom.app
        (sequenceFunctorComplex (.up ℤ) L K).X₃) ≫
        DerivedCategory.triangleOfSESδ
          (sequenceFunctorComplex_map_exact (.up ℤ) L hL E K) ≫
          (E.mapDerivedCategoryFactors.inv.app
            (sequenceFunctorComplex (.up ℤ) L K).X₁)⟦(1 : ℤ)⟧' ≫
            (E.mapDerivedCategory.commShiftIso (1 : ℤ)).inv.app
              (DerivedCategory.Q.obj (sequenceFunctorComplex (.up ℤ) L K).X₁) := by
  simpa only using DerivedCategory.map_triangleOfSESδ E
    (sequenceFunctorComplex_shortExact (.up ℤ) L hL K)

end CochainDerivedTransport

end CategoryTheory.ShortComplex

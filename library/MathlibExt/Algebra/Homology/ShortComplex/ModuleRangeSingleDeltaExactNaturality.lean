/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ModuleRangeSingleDeltaCharts

/-!
# Exact coefficient/source squares for original module comparison sequences

For Ring R, use the actual canonical kernel/range and range/cokernel sequence
functors of module arrows. Independent additive exact E,G:ModuleCat R→D and
an actual coefficient transformation τ give joint naturality of their native
connecting maps. The preferred original kernel and quotient charts are mapped
by E and G themselves; no expected exact comparison or changed sequence is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v uD vD tD

variable {R : Type uR} [Ring R]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  (E G : ModuleCat.{v} R ⥤ D) [E.Additive] [G.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **The original kernel/range extension is jointly natural after exact coefficients.**
For actual α:f→g over Ring R and τ:E→G, map its existing kernel/range
sequence morphism by E and apply τ at the target sequence. The first and
third endpoint coefficients intertwine the native δ of the genuine mapped
original SES. The native target shift is +1, without an inserted minus sign.

Source: derived here.
-/
theorem moduleKernelRangeSingleDelta_joint_exact
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) (τ : E ⟶ G) :
    ((moduleKernelRangeSequence_shortExact f).map_of_exact E).singleδ ≫
        ((singleFunctor D 0).map
          (E.map (moduleKernelRangeSequenceFunctor.map α).τ₁ ≫
            τ.app (moduleKernelRangeSequenceFunctor.obj g).X₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (E.map (moduleKernelRangeSequenceFunctor.map α).τ₃ ≫
            τ.app (moduleKernelRangeSequenceFunctor.obj g).X₃) ≫
        ((moduleKernelRangeSequence_shortExact g).map_of_exact G).singleδ :=
  singleDelta_joint_exact_naturality (moduleKernelRangeSequence_shortExact f)
    (moduleKernelRangeSequence_shortExact g) (moduleKernelRangeSequenceFunctor.map α) τ

/-- **The original range/cokernel extension is jointly natural after exact coefficients.**
For actual α:f→g and τ:E→G, use the existing range/cokernel SES morphism.
Its first range component and third quotient component give the coefficient
endpoint maps Eαᵢ;τgᵢ. They intertwine the native δ maps of the same original
sequences mapped by E,G; neither quotient exactness nor a connecting square is assumed.

Source: derived here.
-/
theorem moduleRangeCokernelSingleDelta_joint_exact
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) (τ : E ⟶ G) :
    ((moduleRangeCokernelSequence_shortExact f).map_of_exact E).singleδ ≫
        ((singleFunctor D 0).map
          (E.map (moduleRangeCokernelSequenceFunctor.map α).τ₁ ≫
            τ.app (moduleRangeCokernelSequenceFunctor.obj g).X₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (E.map (moduleRangeCokernelSequenceFunctor.map α).τ₃ ≫
            τ.app (moduleRangeCokernelSequenceFunctor.obj g).X₃) ≫
        ((moduleRangeCokernelSequence_shortExact g).map_of_exact G).singleδ :=
  singleDelta_joint_exact_naturality (moduleRangeCokernelSequence_shortExact f)
    (moduleRangeCokernelSequence_shortExact g) (moduleRangeCokernelSequenceFunctor.map α) τ

/-- **Mapped preferred kernel charts retain the joint exact source/coefficient square.**
For α:f→g and τ:E→G, let bf be E.mapIso of the original firstIso at f
and cg be G.mapIso of the original firstIso at g. The charted kernel
endpoint map is bf⁻¹;Eα₁;τg₁;cg, while the range endpoint remains
Eα₃;τg₃. These are actual mapped original coordinates of the same SES.

Source: derived here.
-/
theorem moduleKernelRangeSingleDelta_joint_exact_charts
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) (τ : E ⟶ G) :
    singleDeltaInCharts ((moduleKernelRangeSequence_shortExact f).map_of_exact E)
        (E.mapIso (moduleKernelRangeSequence_firstIso f)) (Iso.refl _) ≫
      ((singleFunctor D 0).map
        ((E.mapIso (moduleKernelRangeSequence_firstIso f)).inv ≫
          E.map (moduleKernelRangeSequenceFunctor.map α).τ₁ ≫
            τ.app (moduleKernelRangeSequenceFunctor.obj g).X₁ ≫
              (G.mapIso (moduleKernelRangeSequence_firstIso g)).hom))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (E.map (moduleKernelRangeSequenceFunctor.map α).τ₃ ≫
            τ.app (moduleKernelRangeSequenceFunctor.obj g).X₃) ≫
        singleDeltaInCharts ((moduleKernelRangeSequence_shortExact g).map_of_exact G)
          (G.mapIso (moduleKernelRangeSequence_firstIso g)) (Iso.refl _) := by
  simpa only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id] using
    singleDeltaInCharts_joint_exact_naturality
      (moduleKernelRangeSequence_shortExact f) (moduleKernelRangeSequence_shortExact g)
      (moduleKernelRangeSequenceFunctor.map α) τ
      (E.mapIso (moduleKernelRangeSequence_firstIso f)) (Iso.refl _)
      (G.mapIso (moduleKernelRangeSequence_firstIso g)) (Iso.refl _)

/-- **Mapped preferred quotient charts retain the joint exact source/coefficient square.**
For α,τ, use E.mapIso(lastIso f) and G.mapIso(lastIso g) at the original
quotient endpoints. The charted source map is bf⁻¹;Eα₃;τg₃;cg and the
shifted range map is Eα₁;τg₁. The native δ square therefore holds in
these preferred actual quotient coordinates, preserving their inverse orientation.

Source: derived here.
-/
theorem moduleRangeCokernelSingleDelta_joint_exact_charts
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) (τ : E ⟶ G) :
    singleDeltaInCharts ((moduleRangeCokernelSequence_shortExact f).map_of_exact E)
        (Iso.refl _) (E.mapIso (moduleRangeCokernelSequence_lastIso f)) ≫
      ((singleFunctor D 0).map
        (E.map (moduleRangeCokernelSequenceFunctor.map α).τ₁ ≫
          τ.app (moduleRangeCokernelSequenceFunctor.obj g).X₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          ((E.mapIso (moduleRangeCokernelSequence_lastIso f)).inv ≫
            E.map (moduleRangeCokernelSequenceFunctor.map α).τ₃ ≫
              τ.app (moduleRangeCokernelSequenceFunctor.obj g).X₃ ≫
                (G.mapIso (moduleRangeCokernelSequence_lastIso g)).hom) ≫
        singleDeltaInCharts ((moduleRangeCokernelSequence_shortExact g).map_of_exact G)
          (Iso.refl _) (G.mapIso (moduleRangeCokernelSequence_lastIso g)) := by
  simpa only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id] using
    singleDeltaInCharts_joint_exact_naturality
      (moduleRangeCokernelSequence_shortExact f) (moduleRangeCokernelSequence_shortExact g)
      (moduleRangeCokernelSequenceFunctor.map α) τ
      (Iso.refl _) (E.mapIso (moduleRangeCokernelSequence_lastIso f))
      (Iso.refl _) (G.mapIso (moduleRangeCokernelSequence_lastIso g))

/-- **The actual kernel/range coefficient-first route has the same native δ square.**
For α,τ, the coefficient-first endpoints τfᵢ;Gαᵢ equal Eαᵢ;τgᵢ by
the actual τ naturality. Thus the same mapped original kernel/range sequences
satisfy the alternative formula, with no change of source or coefficient order.

Source: derived here.
-/
theorem moduleKernelRangeSingleDelta_joint_exact_coefficient_first
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) (τ : E ⟶ G) :
    ((moduleKernelRangeSequence_shortExact f).map_of_exact E).singleδ ≫
        ((singleFunctor D 0).map
          (τ.app (moduleKernelRangeSequenceFunctor.obj f).X₁ ≫
            G.map (moduleKernelRangeSequenceFunctor.map α).τ₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (τ.app (moduleKernelRangeSequenceFunctor.obj f).X₃ ≫
            G.map (moduleKernelRangeSequenceFunctor.map α).τ₃) ≫
        ((moduleKernelRangeSequence_shortExact g).map_of_exact G).singleδ :=
  singleDelta_joint_exact_naturality_coefficient_first (moduleKernelRangeSequence_shortExact f)
    (moduleKernelRangeSequence_shortExact g) (moduleKernelRangeSequenceFunctor.map α) τ

/-- **The actual range/cokernel coefficient-first route keeps the same original extension.**
For α,τ, use τf₁;Gα₁ at the shifted range and τf₃;Gα₃ at the
unshifted quotient. They give the same native connecting square by the actual
coefficient naturality, retaining the original mapped range/cokernel SES.

Source: derived here.
-/
theorem moduleRangeCokernelSingleDelta_joint_exact_coefficient_first
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) (τ : E ⟶ G) :
    ((moduleRangeCokernelSequence_shortExact f).map_of_exact E).singleδ ≫
        ((singleFunctor D 0).map
          (τ.app (moduleRangeCokernelSequenceFunctor.obj f).X₁ ≫
            G.map (moduleRangeCokernelSequenceFunctor.map α).τ₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (τ.app (moduleRangeCokernelSequenceFunctor.obj f).X₃ ≫
            G.map (moduleRangeCokernelSequenceFunctor.map α).τ₃) ≫
        ((moduleRangeCokernelSequence_shortExact g).map_of_exact G).singleδ :=
  singleDelta_joint_exact_naturality_coefficient_first (moduleRangeCokernelSequence_shortExact f)
    (moduleRangeCokernelSequence_shortExact g) (moduleRangeCokernelSequenceFunctor.map α) τ

end CategoryTheory.ShortComplex

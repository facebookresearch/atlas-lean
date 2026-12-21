/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientBoundary

/-!
# Original cycle observables after a coefficient functor

Preservation of the actual outgoing kernel identifies mapped cycles with the
coefficient image of original cycles. The resulting observable retains every
incoming boundary and is natural for coefficient transformations.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace HomologicalComplex

universe uC uD vC vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type*} {c : ComplexShape ι}
  (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c)

/-- The coefficient image of an original cycle observable uses the native kernel iso. -/
def cycleCoefficientObservable (j : ι)
    [PreservesLimit (parallelPair (K.d j (c.next j)) 0) F]
    {X : C} (a : K.cycles j ⟶ X) :
    ((F.mapHomologicalComplex c).obj K).cycles j ⟶ F.obj X :=
  (cycleCoefficientIso F K j).inv ≫ F.map a

/-- The transported observable retains the original coefficient value. -/
@[reassoc]
theorem cycleCoefficientObservable_characteristic (j : ι)
    [PreservesLimit (parallelPair (K.d j (c.next j)) 0) F]
    {X : C} (a : K.cycles j ⟶ X) :
    cycleCoefficientComparison F K j ≫ cycleCoefficientObservable F K j a = F.map a := by
  rw [cycleCoefficientObservable, ← cycleCoefficientIso_hom, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- Every incoming boundary has its original mapped observable value. -/
@[reassoc]
theorem cycleCoefficientObservable_toCycles (i j : ι)
    [PreservesLimit (parallelPair (K.d j (c.next j)) 0) F]
    {X : C} (a : K.cycles j ⟶ X) :
    ((F.mapHomologicalComplex c).obj K).toCycles i j ≫
        cycleCoefficientObservable F K j a = F.map (K.toCycles i j ≫ a) := by
  rw [cycleCoefficientObservable, ← Category.assoc,
    cycleCoefficientIso_inv_toCycles, ← Functor.map_comp]

/-- Postcomposition of the original observable remains coefficient postcomposition. -/
@[reassoc]
theorem cycleCoefficientObservable_comp (j : ι)
    [PreservesLimit (parallelPair (K.d j (c.next j)) 0) F]
    {X Y : C} (a : K.cycles j ⟶ X) (u : X ⟶ Y) :
    cycleCoefficientObservable F K j (a ≫ u) =
      cycleCoefficientObservable F K j a ≫ F.map u := by
  simp only [cycleCoefficientObservable, Functor.map_comp, Category.assoc]

/-- Actual coefficient transformations commute with the transported observable. -/
@[reassoc]
theorem cycleCoefficientObservable_natTrans (G : C ⥤ D) [G.Additive] (j : ι)
    [PreservesLimit (parallelPair (K.d j (c.next j)) 0) F]
    [PreservesLimit (parallelPair (K.d j (c.next j)) 0) G]
    (α : F ⟶ G) {X : C} (a : K.cycles j ⟶ X) :
    HomologicalComplex.cyclesMap ((NatTrans.mapHomologicalComplex α c).app K) j ≫
        cycleCoefficientObservable G K j a =
      cycleCoefficientObservable F K j a ≫ α.app X := by
  have hc := cycleCoefficientComparison_natTrans
    (F := F) (G := G) (K := K) (i := j) α
  apply (cancel_epi (cycleCoefficientComparison F K j)).1
  rw [← Category.assoc, ← hc, Category.assoc,
    cycleCoefficientObservable_characteristic, ← Category.assoc,
    cycleCoefficientObservable_characteristic]
  exact (α.naturality a).symm

end HomologicalComplex

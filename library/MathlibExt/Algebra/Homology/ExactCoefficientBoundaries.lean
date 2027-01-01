/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public meta import Mathlib.Tactic.Ext

/-!
# Exact coefficient comparisons for boundaries and homology

An exact additive functor preserves the native cycle kernel, homology
quotient and boundary kernel. The comparisons retain the native inclusions
and projections and are natural in transformations of exact functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v v' u u' w

namespace HomologicalComplex.ExactCoefficient

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}

variable (K : HomologicalComplex C c) (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

def cyclesIso (i : ι) :
    ((F.mapHomologicalComplex c).obj K).cycles i ≅ F.obj (K.cycles i) :=
  (K.sc i).mapCyclesIso F

def homologyIso (i : ι) :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) :=
  (K.sc i).mapHomologyIso F

@[reassoc (attr := simp)]
theorem cyclesIso_hom_iCycles (i : ι) :
    (cyclesIso K F i).hom ≫ F.map (K.iCycles i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i :=
  (K.sc i).mapCyclesIso_hom_iCycles F

/-- The exact comparison intertwines the native cycles-to-homology projections. -/
@[reassoc]
theorem homologyπ_homologyIso_hom (i : ι) :
    ((F.mapHomologicalComplex c).obj K).homologyπ i ≫ (homologyIso K F i).hom =
      (cyclesIso K F i).hom ≫ F.map (K.homologyπ i) := by
  let S := K.sc i
  let h := S.homologyData.left
  change (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
    (S.mapCyclesIso F).hom ≫ F.map S.homologyπ
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq h F,
    ShortComplex.LeftHomologyData.mapCyclesIso_eq h F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  let a := (h.map F).cyclesIso.hom
  have hmap : F.map h.π ≫ F.map h.homologyIso.inv =
      F.map h.cyclesIso.inv ≫ F.map S.homologyπ :=
    (F.map_comp h.π h.homologyIso.inv).symm.trans
      ((F.congr_map h.π_comp_homologyIso_inv).trans (F.map_comp h.cyclesIso.inv S.homologyπ))
  change a ≫ (F.map h.π ≫ F.map h.homologyIso.inv) =
    (a ≫ F.map h.cyclesIso.inv) ≫ F.map S.homologyπ
  exact (congrArg (fun g => a ≫ g) hmap).trans
    (Category.assoc a (F.map h.cyclesIso.inv) (F.map S.homologyπ)).symm

variable {F} {G : C ⥤ D} [G.Additive] [G.PreservesHomology]

@[reassoc]
theorem cyclesIso_natTrans (τ : F ⟶ G) (i : ι) :
    cyclesMap ((τ.mapHomologicalComplex c).app K) i ≫ (cyclesIso K G i).hom =
      (cyclesIso K F i).hom ≫ τ.app (K.cycles i) := by
  letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology G
  apply (cancel_mono (G.map (K.iCycles i))).1
  rw [Category.assoc, cyclesIso_hom_iCycles, cyclesMap_i]
  rw [Category.assoc, ← τ.naturality, ← Category.assoc, cyclesIso_hom_iCycles]
  rfl

@[reassoc]
theorem homologyIso_natTrans (τ : F ⟶ G) (i : ι) :
    homologyMap ((τ.mapHomologicalComplex c).app K) i ≫ (homologyIso K G i).hom =
      (homologyIso K F i).hom ≫ τ.app (K.homology i) := by
  let KF := (F.mapHomologicalComplex c).obj K
  let KG := (G.mapHomologicalComplex c).obj K
  let α : KF ⟶ KG := (τ.mapHomologicalComplex c).app K
  let π := K.homologyπ i
  let πF := KF.homologyπ i
  let πG := KG.homologyπ i
  let hF := (homologyIso K F i).hom
  let hG := (homologyIso K G i).hom
  let cF := (cyclesIso K F i).hom
  let cG := (cyclesIso K G i).hom
  let tC := τ.app (K.cycles i)
  let tH := τ.app (K.homology i)
  have hmap : πF ≫ homologyMap α i = cyclesMap α i ≫ πG :=
    homologyπ_naturality α i
  have hπF : πF ≫ hF = cF ≫ F.map π := homologyπ_homologyIso_hom K F i
  have hπG : πG ≫ hG = cG ≫ G.map π := homologyπ_homologyIso_hom K G i
  have hc : cyclesMap α i ≫ cG = cF ≫ tC := cyclesIso_natTrans K τ i
  have hτ : F.map π ≫ tH = tC ≫ G.map π := τ.naturality π
  apply (cancel_epi πF).1
  change πF ≫ (homologyMap α i ≫ hG) = πF ≫ (hF ≫ tH)
  rw [← Category.assoc πF (homologyMap α i) hG, hmap,
    Category.assoc (cyclesMap α i) πG hG, hπG,
    ← Category.assoc (cyclesMap α i) cG (G.map π), hc,
    Category.assoc cF tC (G.map π), ← hτ,
    ← Category.assoc cF (F.map π) tH, ← hπF, Category.assoc πF hF tH]

variable (F)

/-- The exact boundary comparison is the canonical isomorphism between two kernel forks. -/
def boundariesIso (i : ι) :
    ((F.mapHomologicalComplex c).obj K).boundaries i ≅ F.obj (K.boundaries i) := by
  letI : PreservesLimit (parallelPair (K.homologyπ i) 0) F :=
    Functor.PreservesHomology.preservesKernel F _
  let h := KernelFork.mapIsLimit
    (KernelFork.ofι (kernel.ι (K.homologyπ i)) (kernel.condition _))
    (kernelIsKernel (K.homologyπ i)) F
  let α : Arrow.mk (F.map (K.homologyπ i)) ≅
      Arrow.mk (((F.mapHomologicalComplex c).obj K).homologyπ i) :=
    Arrow.isoMk (cyclesIso K F i).symm (homologyIso K F i).symm (by
      let e := cyclesIso K F i
      let a := homologyIso K F i
      let p := F.map (K.homologyπ i)
      let q := ((F.mapHomologicalComplex c).obj K).homologyπ i
      have hq : q ≫ a.hom = e.hom ≫ p := homologyπ_homologyIso_hom K F i
      change e.inv ≫ q = p ≫ a.inv
      exact e.inv_comp_eq.2 ((a.eq_comp_inv.2 hq).trans (Category.assoc e.hom p a.inv)))
  exact (KernelFork.mapIsoOfIsLimit h
    (kernelIsKernel (((F.mapHomologicalComplex c).obj K).homologyπ i)) α).symm

@[reassoc (attr := simp)]
theorem boundariesIso_hom_ι (i : ι) :
    (boundariesIso K F i).hom ≫ F.map (kernel.ι (K.homologyπ i)) =
      kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) ≫
        (cyclesIso K F i).hom := by
  let p := ((F.mapHomologicalComplex c).obj K).homologyπ i
  dsimp only [boundariesIso, Iso.symm_hom, KernelFork.mapIsoOfIsLimit]
  exact KernelFork.mapOfIsLimit_ι (KernelFork.ofι (kernel.ι p) (kernel.condition p)) _ _

variable {F}

@[reassoc]
theorem boundariesIso_natTrans (τ : F ⟶ G) (i : ι) :
    boundariesMap ((τ.mapHomologicalComplex c).app K) i ≫ (boundariesIso K G i).hom =
      (boundariesIso K F i).hom ≫ τ.app (K.boundaries i) := by
  letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology G
  let KF := (F.mapHomologicalComplex c).obj K
  let KG := (G.mapHomologicalComplex c).obj K
  let α : KF ⟶ KG := (τ.mapHomologicalComplex c).app K
  let j : K.boundaries i ⟶ K.cycles i := kernel.ι (K.homologyπ i)
  let jF := kernel.ι (KF.homologyπ i)
  let jG := kernel.ι (KG.homologyπ i)
  let bF := (boundariesIso K F i).hom
  let bG := (boundariesIso K G i).hom
  let cF := (cyclesIso K F i).hom
  let cG := (cyclesIso K G i).hom
  let tB := τ.app (K.boundaries i)
  let tC := τ.app (K.cycles i)
  have hjF : bF ≫ F.map j = jF ≫ cF := boundariesIso_hom_ι K F i
  have hjG : bG ≫ G.map j = jG ≫ cG := boundariesIso_hom_ι K G i
  have hmap : boundariesMap α i ≫ jG = jF ≫ cyclesMap α i := boundariesMap_ι α i
  have hc : cyclesMap α i ≫ cG = cF ≫ tC := cyclesIso_natTrans K τ i
  have hτ : F.map j ≫ tC = tB ≫ G.map j := τ.naturality j
  apply (cancel_mono (G.map j)).1
  change (boundariesMap α i ≫ bG) ≫ G.map j = (bF ≫ tB) ≫ G.map j
  rw [Category.assoc (boundariesMap α i) bG (G.map j), hjG,
    ← Category.assoc (boundariesMap α i) jG cG, hmap,
    Category.assoc jF (cyclesMap α i) cG, hc,
    ← Category.assoc jF cF tC, ← hjF, Category.assoc bF (F.map j) tC, hτ,
    Category.assoc bF tB (G.map j)]

@[simp]
theorem cyclesIso_id_hom (i : ι) : (cyclesIso K (𝟭 C) i).hom = 𝟙 (K.cycles i) := by
  have h : (cyclesIso K (𝟭 C) i).hom ≫ K.iCycles i = K.iCycles i :=
    cyclesIso_hom_iCycles K (𝟭 C) i
  apply (cancel_mono (K.iCycles i)).1
  exact h.trans (Category.id_comp (K.iCycles i)).symm

@[simp]
theorem homologyIso_id_hom (i : ι) : (homologyIso K (𝟭 C) i).hom = 𝟙 (K.homology i) := by
  let π := K.homologyπ i
  have h : π ≫ (homologyIso K (𝟭 C) i).hom = (cyclesIso K (𝟭 C) i).hom ≫ π :=
    homologyπ_homologyIso_hom K (𝟭 C) i
  apply (cancel_epi π).1
  exact h.trans ((congrArg (fun f : K.cycles i ⟶ K.cycles i => f ≫ π)
    (cyclesIso_id_hom K i)).trans ((Category.id_comp π).trans (Category.comp_id π).symm))

@[simp]
theorem boundariesIso_id_hom (i : ι) : (boundariesIso K (𝟭 C) i).hom = 𝟙 (K.boundaries i) := by
  let j : K.boundaries i ⟶ K.cycles i := kernel.ι (K.homologyπ i)
  have h : (boundariesIso K (𝟭 C) i).hom ≫ j = j ≫ (cyclesIso K (𝟭 C) i).hom :=
    boundariesIso_hom_ι K (𝟭 C) i
  apply (cancel_mono j).1
  exact h.trans ((congrArg (fun f : K.cycles i ⟶ K.cycles i => j ≫ f)
    (cyclesIso_id_hom K i)).trans ((Category.comp_id j).trans (Category.id_comp j).symm))

end HomologicalComplex.ExactCoefficient

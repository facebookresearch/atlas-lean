/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ComplexPointUltralimits
public import MathlibExt.AlgebraicGeometry.ComplexUltrafilterValuation
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Properness on complex points

If the image of an ultrafilter converges, the valuative criterion extends its
ultrapower point to the valuation ring of convergent germs. Taking the residue
of this extension gives a limit in the analytic topology. Only existence in
the valuative criterion is needed.
-/

public section

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open scoped Topology

namespace MathlibExt.AlgebraicGeometry.ComplexAnalytification

open ComplexPoints ComplexUltrafilter

variable {ι : Type} {u : Ultrafilter ι} {X Y : Scheme.{0}} {y : X ⟶ Spec (.of ℂ)}
  {p : ι → ComplexPoints y} {x : ComplexPoints y} {U : X.Opens}

private noncomputable abbrev generic (u : Ultrafilter ι) :=
  Spec.map (CommRingCat.ofHom (algebraMap (convergentGerms u) (Germ (u : Filter ι) ℂ)))

private noncomputable abbrev special (u : Ultrafilter ι) :=
  Spec.map (CommRingCat.ofHom (standardPart u))

-- Zariski compactness is used only to find a chart on which to start evaluating.
private lemma eventual_chart (hU : IsCompact (U : Set X))
    (h : ∀ᶠ i in (u : Filter ι), (p i).Mem U) :
    ∃ V : X.Opens, IsAffineOpen V ∧ V ≤ U ∧ ∀ᶠ i in (u : Filter ι), (p i).Mem V := by
  obtain ⟨x, hx, hh⟩ := hU.ultrafilter_le_nhds (u.map fun i ↦ (p i).schemePoint)
    (le_principal_iff.mpr (h.mono fun i hi ↦ ((p i).schemePoint_mem_iff U).mpr hi))
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  have hv : ∀ᶠ i in (u : Filter ι), (p i).schemePoint ∈ V := hh (V.2.mem_nhds hxV)
  exact ⟨V, hV, hVU, hv.mono fun i hi ↦ ((p i).schemePoint_mem_iff V).mp hi⟩

private lemma tendsto_eval (h : Tendsto p (u : Filter ι) (𝓝 x)) (hx : x.Mem U)
    (r : Γ(X, U)) : Tendsto (fun i ↦ evalOrZero r (p i)) (u : Filter ι) (𝓝 (eval r x hx)) := by
  have hc : ContinuousOn (evalOrZero (y := y) r) {q | q.Mem U} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_eval U r).congr fun q ↦ (evalOrZero_of_mem r q.val q.property).symm
  rw [← evalOrZero_of_mem]
  exact (hc.continuousAt ((isOpen_setOf_mem U).mem_nhds hx)).tendsto.comp h

-- A convergent family defines a point over the valuation ring with the given residue.
private lemma exists_extension (h : Tendsto p (u : Filter ι) (𝓝 x)) (hU : IsAffineOpen U)
    (hx : x.Mem U) (hp : ∀ᶠ i in (u : Filter ι), (p i).Mem U) :
    ∃ g : Spec (.of (convergentGerms u)) ⟶ X,
      generic u ≫ g = germPoint p hU hp ∧ special u ≫ g = x.hom := by
  let e : Γ(X, U) ⟶ CommRingCat.of (convergentGerms u) :=
    CommRingCat.ofHom ((germEval p hp).hom.codRestrict (convergentGerms u)
      fun r ↦ ⟨eval r x hx, (tendsto_eval h hx r).germ_tendsto⟩)
  refine ⟨Spec.map e ≫ hU.fromSpec, ?_, ?_⟩
  · rw [generic, ← Spec.map_comp_assoc]
    rfl
  · have he : e ≫ CommRingCat.ofHom (standardPart u) =
        x.hom.appLE U ⊤ hx.ge ≫ (Scheme.ΓSpecIso (.of ℂ)).hom := by
      ext r
      exact standardPart_eq (e r) (tendsto_eval h hx r).germ_tendsto
    rw [special, ← Spec.map_comp_assoc, he, specMap_evaluation]

private lemma chart_comparison {R S : CommRingCat.{0}} (hU : IsAffineOpen U)
    (e : Γ(X, U) ⟶ R) (s : R ⟶ S) (q : Γ(X, U) ⟶ S)
    (h : Spec.map s ≫ Spec.map e ≫ hU.fromSpec = Spec.map q ≫ hU.fromSpec) :
    e ≫ s = q := by
  apply Spec.map_injective
  rw [Spec.map_comp]
  exact (cancel_mono hU.fromSpec).mp ((Category.assoc _ _ _).trans h)

-- On every chart containing the special point, both evaluation maps are
-- obtained from the same map to the valuation ring.
private lemma tendsto_on_chart (hU : IsAffineOpen U)
    (hp : ∀ᶠ i in (u : Filter ι), (p i).Mem U) (g : Spec (.of (convergentGerms u)) ⟶ X)
    (hg : generic u ≫ g = germPoint p hU hp) (hs : special u ≫ g = x.hom)
    {W : X.Opens} (hW : IsAffineOpen W) (hx : x.Mem W) :
    (∀ᶠ i in (u : Filter ι), (p i).Mem W) ∧ ∀ r : Γ(X, W),
      Tendsto (fun i ↦ evalOrZero r (p i)) (u : Filter ι) (𝓝 (eval r x hx)) := by
  have hgw : g ⁻¹ᵁ W = ⊤ := by
    apply Scheme.preimage_eq_top_of_closedPoint_mem
    have h : x.hom (IsLocalRing.closedPoint ℂ) ∈ W := (mem_iff _).mp hx
    rw [← hs] at h
    change g (PrimeSpectrum.comap (standardPart u) (IsLocalRing.closedPoint ℂ)) ∈ W at h
    rw [IsLocalRing.comap_closedPoint] at h
    exact h
  let z := IsLocalRing.closedPoint (Germ (u : Filter ι) ℂ)
  have hz : germPoint p hU hp z ∈ W := by
    rw [← hg]
    change generic u z ∈ g ⁻¹ᵁ W
    rw [hgw]
    trivial
  obtain ⟨hq, he⟩ := germPoint_change_chart p hU hp hW z hz
  let e := g.appLE W ⊤ hgw.ge ≫ (Scheme.ΓSpecIso (.of (convergentGerms u))).hom
  have eg : Spec.map e ≫ hW.fromSpec = g := specMap_evaluation hW g hgw.ge
  have ek := chart_comparison hW e
    (CommRingCat.ofHom (algebraMap (convergentGerms u) (Germ (u : Filter ι) ℂ)))
    (germEval p hq) (by rw [eg]; exact hg.trans he)
  have ec := chart_comparison hW e (CommRingCat.ofHom (standardPart u))
    (x.hom.appLE W ⊤ hx.ge ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
    (by rw [eg, specMap_evaluation]; exact hs)
  refine ⟨hq, fun r ↦ ?_⟩
  have hk : (e r).val = germEval p hq r := ConcreteCategory.congr_hom ek r
  have hc : standardPart u (e r) = eval r x hx := ConcreteCategory.congr_hom ec r
  have ht := tendsto_standardPart (e r)
  rw [hk, hc] at ht
  exact Germ.coe_tendsto.mp ht

private lemma tendsto_of_extension (hU : IsAffineOpen U)
    (hp : ∀ᶠ i in (u : Filter ι), (p i).Mem U) (g : Spec (.of (convergentGerms u)) ⟶ X)
    (hg : generic u ≫ g = germPoint p hU hp) (hs : special u ≫ g = x.hom) :
    Tendsto p (u : Filter ι) (𝓝 x) := by
  rw [nhds_generateFrom]
  refine tendsto_iInf.mpr fun t ↦ tendsto_iInf.mpr ?_
  rintro ⟨hx, V, r, s, ho, rfl⟩
  obtain ⟨hxV, hxr⟩ := mem_basicSet.mp hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV : W ≤ V⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    ((x.schemePoint_mem_iff V).mpr hxV) V.2
  have hw := (x.schemePoint_mem_iff W).mp hxW
  obtain ⟨hmem, ht⟩ := tendsto_on_chart hU hp g hg hs hW hw
  specialize ht (X.presheaf.map (homOfLE hWV).op r)
  rw [eval_map] at ht
  apply tendsto_principal.mpr
  filter_upwards [hmem, ht (ho.mem_nhds hxr)] with i hi hir
  refine ⟨hi.mono hWV, ?_⟩
  change evalOrZero _ (p i) ∈ s at hir
  rwa [evalOrZero_of_mem _ _ hi, eval_map] at hir

private lemma lift_limit (f : X ⟶ Y) [UniversallyClosed f] {y' : Y ⟶ Spec (.of ℂ)}
    (hf : f ≫ y' = y) (b : ComplexPoints y')
    (h : Tendsto (fun i ↦ ComplexPoints.map f hf (p i)) (u : Filter ι) (𝓝 b)) :
    ∃ a : ComplexPoints y, ComplexPoints.map f hf a = b ∧ Tendsto p (u : Filter ι) (𝓝 a) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hb, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ b.schemePoint) isOpen_univ
  have hbW := (b.schemePoint_mem_iff W).mp hb
  have hq : ∀ᶠ i in (u : Filter ι), (ComplexPoints.map f hf (p i)).Mem W :=
    h ((isOpen_setOf_mem W).mem_nhds hbW)
  obtain ⟨V, hV, hVW, hp⟩ := eventual_chart (p := p) (f.isCompact_preimage hW.isCompact) hq
  obtain ⟨η, hη, hηb⟩ := exists_extension h hW hbW hq
  let sq : ValuativeCommSq f := {
    R := convergentGerms u
    K := Germ (u : Filter ι) ℂ
    i₁ := germPoint p hV hp
    i₂ := η
    commSq := ⟨(germPoint_map p f hf hV hW hVW hp hq).trans hη.symm⟩ }
  have hvc : ValuativeCriterion.Existence f := by
    have hc : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at hc
    exact hc.1
  have := hvc sq
  let g := sq.commSq.lift
  have hg : generic u ≫ g = germPoint p hV hp := sq.commSq.fac_left
  have hgf : g ≫ f = η := sq.commSq.fac_right
  have he : (special u ≫ g) ≫ f = b.hom := by rw [Category.assoc, hgf, hηb]
  let a : ComplexPoints y := ⟨special u ≫ g, by rw [← hf, ← Category.assoc, he, hom_comp]⟩
  exact ⟨a, ComplexPoints.ext he, tendsto_of_extension hV hp g hg (x := a) rfl⟩

/-- A universally closed morphism of schemes over `ℂ` induces a proper map on
complex points with their analytic topology. -/
theorem isProperMap_spaceMap {A B : Over (Spec (.of ℂ))} (f : A ⟶ B) [UniversallyClosed f.left] :
    IsProperMap (spaceMap f) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨(spaceMap f).hom.continuous, ?_⟩
  intro u b h
  obtain ⟨a, he, ha⟩ := lift_limit (p := id) (u := u) f.left f.w b h
  exact ⟨a, he, tendsto_id'.mp ha⟩

end MathlibExt.AlgebraicGeometry.ComplexAnalytification

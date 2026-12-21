/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Codex
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomology
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Additive functors and the represented homology of split complexes

An actual source kernel or cokernel of a morphism with a generalized inverse
is preserved by an additive functor. Applying this to the differentials and
the induced cycle/cocycle maps of a split complex earns the native local
homology-preservation certificates. The source homology data therefore maps
to genuine homology data in the target, without a global homology hypothesis
on the target category or a mapped-homology premise.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w uD vD

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]

private def mapKernelForkOfGeneralizedInverse {X Y : C} {f : X ⟶ Y}
    (c : KernelFork f) (hc : IsLimit c)
    (s : Y ⟶ X) (hs : f ≫ s ≫ f = f)
    (F : C ⥤ D) [F.Additive] : IsLimit (c.map F) := by
  let p := 𝟙 X - f ≫ s
  have hp : p ≫ f = 0 := by
    simp only [p, Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, sub_self]
  let r := hc.lift (KernelFork.ofι p hp)
  have hr : r ≫ c.ι = p := hc.fac _ WalkingParallelPair.zero
  have hir : c.ι ≫ r = 𝟙 c.pt := by
    apply Fork.IsLimit.hom_ext hc
    rw [Category.assoc, hr, Category.id_comp]
    simp only [p, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      c.condition, zero_comp, sub_zero]
  exact KernelFork.IsLimit.ofι (F.map c.ι) (c.map_condition F)
    (fun {_} k _ => k ≫ F.map r)
    (fun {_} k hk => by
      calc
        _ = k ≫ F.map p := by rw [Category.assoc, ← F.map_comp, hr]
        _ = k := by
          simp only [p, F.map_sub, F.map_id, F.map_comp, Preadditive.comp_sub,
            Category.comp_id, ← Category.assoc, hk, zero_comp, sub_zero])
    (fun {_} k _ m hm => by
      calc
        m = (m ≫ F.map c.ι) ≫ F.map r := by
          rw [Category.assoc, ← F.map_comp, hir, F.map_id, Category.comp_id]
        _ = k ≫ F.map r := by rw [hm])

private def mapCokernelCoforkOfGeneralizedInverse {X Y : C} {f : X ⟶ Y}
    (c : CokernelCofork f) (hc : IsColimit c)
    (s : Y ⟶ X) (hs : f ≫ s ≫ f = f)
    (F : C ⥤ D) [F.Additive] : IsColimit (c.map F) := by
  let p := 𝟙 Y - s ≫ f
  have hp : f ≫ p = 0 := by
    simp only [p, Preadditive.comp_sub, Category.comp_id, hs, sub_self]
  let r := hc.desc (CokernelCofork.ofπ p hp)
  have hr : c.π ≫ r = p := hc.fac _ WalkingParallelPair.one
  have hir : r ≫ c.π = 𝟙 c.pt := by
    apply Cofork.IsColimit.hom_ext hc
    rw [← Category.assoc, hr, Category.comp_id]
    simp only [p, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      c.condition, comp_zero, sub_zero]
  exact CokernelCofork.IsColimit.ofπ (F.map c.π) (c.map_condition F)
    (fun {_} k _ => F.map r ≫ k)
    (fun {_} k hk => by
      calc
        _ = F.map p ≫ k := by rw [← Category.assoc, ← F.map_comp, hr]
        _ = k := by
          simp only [p, F.map_sub, F.map_id, F.map_comp, Preadditive.sub_comp,
            Category.id_comp, Category.assoc, hk, comp_zero, sub_zero])
    (fun {_} k _ m hm => by
      calc
        m = F.map r ≫ (F.map c.π ≫ m) := by
          rw [← Category.assoc, ← F.map_comp, hir, F.map_id, Category.id_comp]
        _ = F.map r ≫ k := by rw [hm])

private theorem preservesKernelOfGeneralizedInverse {X Y : C} {f : X ⟶ Y}
    (c : KernelFork f) (hc : IsLimit c)
    (s : Y ⟶ X) (hs : f ≫ s ≫ f = f)
    (F : C ⥤ D) [F.Additive] : PreservesLimit (parallelPair f 0) F :=
  preservesLimit_of_preserves_limit_cone hc
    ((c.isLimitMapConeEquiv F).symm (mapKernelForkOfGeneralizedInverse c hc s hs F))

private theorem preservesCokernelOfGeneralizedInverse {X Y : C} {f : X ⟶ Y}
    (c : CokernelCofork f) (hc : IsColimit c)
    (s : Y ⟶ X) (hs : f ≫ s ≫ f = f)
    (F : C ⥤ D) [F.Additive] : PreservesColimit (parallelPair f 0) F :=
  preservesColimit_of_preserves_colimit_cocone hc
    ((c.isColimitMapCoconeEquiv F).symm
      (mapCokernelCoforkOfGeneralizedInverse c hc s hs F))

variable {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}

/-- An additive functor preserves every represented left homology data of
a split complex at the indicated degree. -/
theorem Splitting.preservesLeftHomologyOf
    (s : Splitting K) (F : C ⥤ D) [F.Additive] (i : ι) :
    F.PreservesLeftHomologyOf (K.sc i) := by
  refine ⟨fun h => ?_⟩
  have hf : (K.sc i).f ≫ s.hom i (c.prev i) ≫ (K.sc i).f = (K.sc i).f :=
    s.d_h_d (c.prev i) i
  have hg : (K.sc i).g ≫ s.hom (c.next i) i ≫ (K.sc i).g = (K.sc i).g :=
    s.d_h_d i (c.next i)
  have hf' : h.f' ≫ (h.i ≫ s.hom i (c.prev i)) ≫ h.f' = h.f' := by
    apply (cancel_mono h.i).1
    calc
      _ = (h.f' ≫ h.i) ≫ s.hom i (c.prev i) ≫ (h.f' ≫ h.i) := by
        simp only [Category.assoc]
      _ = (K.sc i).f := by rw [h.f'_i, hf]
      _ = h.f' ≫ h.i := h.f'_i.symm
  exact {
    g := preservesKernelOfGeneralizedInverse (KernelFork.ofι h.i h.wi) h.hi
      (s.hom (c.next i) i) hg F
    f' := preservesCokernelOfGeneralizedInverse (CokernelCofork.ofπ h.π h.wπ) h.hπ
      (h.i ≫ s.hom i (c.prev i)) hf' F }

/-- An additive functor preserves every represented right homology data of
a split complex at the indicated degree. -/
theorem Splitting.preservesRightHomologyOf
    (s : Splitting K) (F : C ⥤ D) [F.Additive] (i : ι) :
    F.PreservesRightHomologyOf (K.sc i) := by
  refine ⟨fun h => ?_⟩
  have hf : (K.sc i).f ≫ s.hom i (c.prev i) ≫ (K.sc i).f = (K.sc i).f :=
    s.d_h_d (c.prev i) i
  have hg : (K.sc i).g ≫ s.hom (c.next i) i ≫ (K.sc i).g = (K.sc i).g :=
    s.d_h_d i (c.next i)
  have hg' : h.g' ≫ (s.hom (c.next i) i ≫ h.p) ≫ h.g' = h.g' := by
    apply (cancel_epi h.p).1
    calc
      _ = (h.p ≫ h.g') ≫ s.hom (c.next i) i ≫ (h.p ≫ h.g') := by
        simp only [Category.assoc]
      _ = (K.sc i).g := by rw [h.p_g', hg]
      _ = h.p ≫ h.g' := h.p_g'.symm
  exact {
    f := preservesCokernelOfGeneralizedInverse (CokernelCofork.ofπ h.p h.wp) h.hp
      (s.hom i (c.prev i)) hf F
    g' := preservesKernelOfGeneralizedInverse (KernelFork.ofι h.ι h.wι) h.hι
      (s.hom (c.next i) i ≫ h.p) hg' F }

/-- An additive functor maps the represented homology data of a split source
complex with homology in the chosen degree to genuine target homology data. -/
def Splitting.mappedHomologyData
    (s : Splitting K) (F : C ⥤ D) [F.Additive] (i : ι) [K.HasHomology i] :
    ((K.sc i).map F).HomologyData := by
  letI := s.preservesLeftHomologyOf F i
  letI := s.preservesRightHomologyOf F i
  exact (K.sc i).homologyData.map F

/-- Native homology of the actual mapped complex is earned locally from
the source homology data and splitting. -/
theorem Splitting.hasHomology_map
    (s : Splitting K) (F : C ⥤ D) [F.Additive] (i : ι) [K.HasHomology i] :
    ((F.mapHomologicalComplex c).obj K).HasHomology i := by
  change ((K.sc i).map F).HasHomology
  exact CategoryTheory.ShortComplex.HasHomology.mk' (s.mappedHomologyData F i)

/-- For a split source complex with homology in the chosen degree and an additive
functor, the homology of the mapped complex identifies with the image of the
represented source homology. -/
def Splitting.mapHomologyIso
    (s : Splitting K) (F : C ⥤ D) [F.Additive] (i : ι) [K.HasHomology i] :
    letI := s.hasHomology_map F i
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) := by
  letI := s.preservesLeftHomologyOf F i
  letI := s.preservesRightHomologyOf F i
  letI := s.hasHomology_map F i
  exact (K.sc i).mapHomologyIso F

/-- The native mapped-homology comparison is natural for independently
chosen splittings, assuming only source homology at the selected degree. -/
@[reassoc]
theorem Splitting.mapHomologyIso_naturality
    (s : Splitting K) (t : Splitting L) (f : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (i : ι) [K.HasHomology i] [L.HasHomology i] :
    letI := s.hasHomology_map F i
    letI := t.hasHomology_map F i
    homologyMap ((F.mapHomologicalComplex c).map f) i ≫
        (t.mapHomologyIso F i).hom =
      (s.mapHomologyIso F i).hom ≫ F.map (homologyMap f i) := by
  letI := s.preservesLeftHomologyOf F i
  letI := s.preservesRightHomologyOf F i
  letI := t.preservesLeftHomologyOf F i
  letI := t.preservesRightHomologyOf F i
  letI := s.hasHomology_map F i
  letI := t.hasHomology_map F i
  exact CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor C c i).map f) F

/-- The actual native homology comparison does not depend on the splitting
used to earn its preservation certificates. -/
theorem Splitting.mapHomologyIso_eq (s t : Splitting K)
    (F : C ⥤ D) [F.Additive] (i : ι) [K.HasHomology i] :
    letI := s.hasHomology_map F i
    s.mapHomologyIso F i = t.mapHomologyIso F i := by
  rfl

section GlobalSourceHomology

variable [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]

/-- The actual inclusion, complex morphism and projection induce the native
map on source homology, independently of the two splittings. -/
theorem Splitting.homologyInclusion_comp_map_comp_projection
    (s : Splitting K) (t : Splitting L) (f : K ⟶ L) :
    s.homologyInclusion ≫ f ≫ t.homologyProjection = homologyZeroComplexMap f := by
  ext i
  change s.homologyInclusionComponent i ≫ f.f i ≫ t.homologyProjection.f i =
    homologyMap f i
  have hb : prevD i s.normalize.hom ≫ f.f i ≫ t.homologyProjection.f i = 0 := by
    change (s.normalize.hom i (c.prev i) ≫ K.d (c.prev i) i) ≫
      f.f i ≫ t.homologyProjection.f i = 0
    rw [Category.assoc, ← f.comm_assoc, t.d_homologyProjection_f, comp_zero, comp_zero]
  have hcycle : K.iCycles i ≫ f.f i ≫ t.homologyProjection.f i =
      K.homologyπ i ≫ homologyMap f i := by
    rw [← Category.assoc, ← cyclesMap_i f i, Category.assoc,
      t.iCycles_homologyProjection_f]
    exact (homologyπ_naturality f i).symm
  apply (cancel_epi (K.homologyπ i)).1
  have hp : (𝟙 (K.X i) - prevD i s.normalize.hom) ≫
      (f.f i ≫ t.homologyProjection.f i) = f.f i ≫ t.homologyProjection.f i := by
    rw [Preadditive.sub_comp, Category.id_comp, hb, sub_zero]
  have hstart : K.homologyπ i ≫
      (s.homologyInclusionComponent i ≫ f.f i ≫ t.homologyProjection.f i) =
      (K.iCycles i ≫ (𝟙 (K.X i) - prevD i s.normalize.hom)) ≫
        (f.f i ≫ t.homologyProjection.f i) :=
    (Category.assoc (K.homologyπ i) (s.homologyInclusionComponent i)
      (f.f i ≫ t.homologyProjection.f i)).symm.trans
        (congrArg (fun g : K.cycles i ⟶ K.X i => g ≫
          (f.f i ≫ t.homologyProjection.f i))
            (s.homologyπ_homologyInclusionComponent i))
  have hmiddle : (K.iCycles i ≫ (𝟙 (K.X i) - prevD i s.normalize.hom)) ≫
      (f.f i ≫ t.homologyProjection.f i) = K.iCycles i ≫
        (f.f i ≫ t.homologyProjection.f i) :=
    (Category.assoc (K.iCycles i) (𝟙 (K.X i) - prevD i s.normalize.hom)
      (f.f i ≫ t.homologyProjection.f i)).trans
        (congrArg (fun g : K.X i ⟶ L.homology i => K.iCycles i ≫ g) hp)
  exact hstart.trans (hmiddle.trans hcycle)

end GlobalSourceHomology

end HomologicalComplex

end

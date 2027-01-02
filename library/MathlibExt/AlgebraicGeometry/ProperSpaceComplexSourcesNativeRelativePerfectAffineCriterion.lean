/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

@[expose] public section

/-!
# Native relative perfect affine criterion

`native_relative_perfect_affine_criterion` compares the relative Tor bound of a finite projective
resolution with bounded flat affine presentations. A Tor-bounded resolution is truncated one
degree below its lower Tor bound, where the edge cokernel is finitely presented and flat over
the coefficient ring.
Conversely, a bounded flat pseudo-coherent presentation receives a bounded-above finite free
resolution, built degree by degree from generators of finitely generated cycle modules; it is
lifted along the derived comparison, and its tensor tests are bounded by the presentation.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

universe u

open CategoryTheory.MonoidalCategory

open CategoryTheory.MonoidalCategory

section Helpers

attribute [local instance] HasDerivedCategory.standard

variable {A B : CommRingCat.{u}} {K : CochainComplex (ModuleCat.{u} B) ℤ}

private lemma flat_restrict (α : A ⟶ B) (h : RingHom.Flat α.hom)
    (N : ModuleCat.{u} B) [Module.Projective B N] :
    Module.Flat A ((ModuleCat.restrictScalars α.hom).obj N) := by
  let := α.hom.toAlgebra
  have : Module.Flat A B := h
  let : Module A N := Module.compHom N α.hom
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Flat.trans A B N

private lemma mono_map_fromOpcycles (S : ShortComplex (ModuleCat.{u} B))
    (F : ModuleCat.{u} B ⥤ ModuleCat.{u} A) [F.Additive] [PreservesFiniteColimits F]
    (h : (S.map F).Exact) : Mono (F.map S.fromOpcycles) := by
  have hc := CokernelCofork.mapIsColimit _ S.opcyclesIsCokernel F
  let e := (S.map F).isoOpcyclesOfIsColimit hc
  have he : F.map S.pOpcycles ≫ e.hom = (S.map F).pOpcycles :=
    (S.map F).π_isoOpcyclesOfIsColimit_hom hc
  have eq : F.map S.fromOpcycles = e.hom ≫ (S.map F).fromOpcycles := by
    rw [← cancel_epi (F.map S.pOpcycles), ← F.map_comp, S.p_fromOpcycles,
      ← Category.assoc, he, ShortComplex.p_fromOpcycles]
    rfl
  rw [eq]
  have := h.mono_fromOpcycles
  infer_instance

private lemma flat_of_tensor_mono {X Y : ModuleCat.{u} A} (f : X ⟶ Y)
    [Module.Flat A Y] (h : ∀ M : ModuleCat.{u} A, Mono ((tensorRight M).map f)) :
    Module.Flat A X := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ g hg
  let a : ModuleCat.of A N ⟶ ModuleCat.of A P := ModuleCat.ofHom g
  have : Mono a := (ModuleCat.mono_iff_injective _).2 hg
  suffices Mono ((tensorLeft X).map a) from (ModuleCat.mono_iff_injective _).1 this
  have := h (ModuleCat.of A N)
  have hm : Mono ((tensorLeft X).map a ≫ (tensorRight (ModuleCat.of A P)).map f) := by
    change Mono (X ◁ a ≫ f ▷ _)
    rw [whisker_exchange]
    exact mono_comp ((tensorRight (ModuleCat.of A N)).map f) ((tensorLeft Y).map a)
  exact mono_of_mono ((tensorLeft X).map a) ((tensorRight (ModuleCat.of A P)).map f)

private lemma fp_opcycles (S : ShortComplex (ModuleCat.{u} B))
    [Module.Finite B S.X₁] [Module.FinitePresentation B S.X₂] :
    Module.FinitePresentation B S.opcycles := by
  have h := (ShortComplex.mk S.f S.pOpcycles S.f_pOpcycles).exact_of_g_is_cokernel
    S.opcyclesIsCokernel
  apply Module.finitePresentation_of_surjective S.pOpcycles.hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  have he : Function.Exact S.f.hom S.pOpcycles.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h
  rw [LinearMap.exact_iff.mp he]
  exact Submodule.fg_range _

private lemma pseudo_of_resolution (r : PseudoCoherentResolution B K) :
    IsPseudoCoherentComplex B K := by
  intro m
  let e := ComplexShape.embeddingUpIntGE (m - 1)
  let t := r.complex.ιStupidTrunc e
  have iso (i : ℤ) (hi : m - 1 ≤ i) : IsIso (t.f i) :=
    r.complex.isIso_ιStupidTrunc_f e (i := (i - (m - 1)).toNat) (by
      change m - 1 + ((i - (m - 1)).toNat : ℤ) = i
      omega)
  have zero (i : ℤ) (hi : i < m - 1) : IsZero ((r.complex.stupidTrunc e).X i) :=
    r.complex.isZero_stupidTrunc_X e i (fun j => by change m - 1 + (j : ℤ) ≠ i; omega)
  let P : StrictPerfectComplex B :=
    { complex := r.complex.stupidTrunc e
      lower := m - 1
      upper := r.upper
      outside := by
        intro i hi
        by_cases h : i < m - 1
        · exact zero i h
        have := iso i (le_of_not_gt h)
        exact (r.above i (hi.resolve_left h)).of_iso (asIso (t.f i))
      finite := by
        intro i
        rcases lt_or_ge i (m - 1) with h | h
        · have := ModuleCat.isZero_iff_subsingleton.mp (zero i h)
          infer_instance
        have := iso i h
        have := r.finite i
        exact Module.Finite.of_surjective (inv (t.f i)).hom
          ((ModuleCat.epi_iff_surjective _).1 inferInstance)
      projective := by
        intro i
        rcases lt_or_ge i (m - 1) with h | h
        · have := ModuleCat.isZero_iff_subsingleton.mp (zero i h)
          infer_instance
        have := iso i h
        have := r.projective i
        exact Module.Projective.of_equiv' (asIso (t.f i)).symm.toLinearEquiv }
  refine ⟨P, DerivedCategory.Q.map (t ≫ r.augmentation), ?_⟩
  intro i hi
  have : QuasiIsoAt t i := by
    have := iso i (by omega)
    have := iso (i - 1) (by omega)
    have := iso (i + 1) (by omega)
    rw [quasiIsoAt_iff' t (i - 1) i (i + 1) (by simp) (by simp)]
    exact @ShortComplex.quasiIso_of_epi_of_isIso_of_mono _ _ _ _ _ _ _ _
      (inferInstanceAs (Epi (t.f (i - 1)))) (iso i (by omega))
      (inferInstanceAs (Mono (t.f (i + 1))))
  have := r.quasiIso
  change IsIso ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).map
    (t ≫ r.augmentation))
  rw [NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ i)]
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance

private lemma affine_truncation (α : A ⟶ B) (hf : RingHom.Flat α.hom)
    (h : IsCanonicalRelativePerfect α hf K) : HasRelativePerfectPresentation α K := by
  obtain ⟨r, l, _, ht⟩ := h
  let n := l - 1
  let F : ModuleCat.{u} B ⥤ ModuleCat.{u} A := ModuleCat.restrictScalars α.hom
  have test (i : ℤ) (hi : i < l) (M : ModuleCat.{u} A) :
      ((r.complex.sc i).map (F ⋙ tensorRight M)).Exact :=
    (HomologicalComplex.exactAt_iff_isZero_homology (restrictedTensorComplex α r M) i).2
      (ht M i (.inl hi))
  have bound : r.complex.IsGE n := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    apply (ShortComplex.exact_map_iff_of_faithful (r.complex.sc i) F).mp
    have ht' : (((r.complex.sc i).map F).map (tensorRight (𝟙_ (ModuleCat.{u} A)))).Exact :=
      test i (by unfold n at hi; omega) _
    exact ShortComplex.exact_of_iso
      (((r.complex.sc i).map F).mapNatIso (rightUnitorNatIso _)) ht'
  have fin (i : ℤ) : Module.FinitePresentation B (r.complex.X i) := by
    have := r.projective i
    have := r.finite i
    exact Module.finitePresentation_of_projective _ _
  have flat (i : ℤ) : Module.Flat A (F.obj (r.complex.X i)) := by
    have := r.projective i
    exact flat_restrict α hf _
  have edge : Module.Flat A (F.obj (r.complex.opcycles n)) := by
    have : Module.Flat A (F.obj (r.complex.sc n).X₃) := flat _
    apply flat_of_tensor_mono (F.map (r.complex.sc n).fromOpcycles)
    intro M
    exact mono_map_fromOpcycles _ (F ⋙ tensorRight M) (test n (by unfold n; omega) M)
  have q : QuasiIso (r.complex.πTruncGE n) :=
    (r.complex.quasiIso_πTruncGE_iff n).mpr bound
  have := r.quasiIso
  let a := asIso (DerivedCategory.Q.map (r.complex.πTruncGE n))
  let b := asIso (DerivedCategory.Q.map r.augmentation)
  have hz (i : ℤ) (hi : i < n) : IsZero ((r.complex.truncGE n).X i) :=
    (r.complex.truncGE n).isZero_of_isStrictlyGE n i hi
  refine ⟨⟨r.complex.truncGE n, n, max n r.upper, ?_, ?_, ?_, ?_⟩, ⟨a.symm ≪≫ b⟩⟩
  · intro i hi
    rcases hi with hi | hi
    · exact hz i hi
    exact (r.above i (by omega)).of_iso (r.complex.truncGEXIso n i (by omega))
  · intro i
    rcases lt_trichotomy i n with hi | he | hi
    · have := ModuleCat.isZero_iff_subsingleton.mp (hz i hi)
      exact Module.finitePresentation_of_projective _ _
    · subst i
      have : Module.Finite B (r.complex.sc n).X₁ := r.finite _
      have : Module.FinitePresentation B (r.complex.sc n).X₂ := fin n
      have : Module.FinitePresentation B (r.complex.opcycles n) := fp_opcycles (r.complex.sc n)
      exact Module.FinitePresentation.of_equiv
        (r.complex.truncGEXIsoOpcycles n).symm.toLinearEquiv
    · have := fin i
      exact Module.FinitePresentation.of_equiv (r.complex.truncGEXIso n i hi).symm.toLinearEquiv
  · intro i
    rcases lt_trichotomy i n with hi | he | hi
    · have := ModuleCat.isZero_iff_subsingleton.mp (F.map_isZero (hz i hi))
      infer_instance
    · subst i
      exact Module.Flat.of_linearEquiv (F.mapIso (r.complex.truncGEXIsoOpcycles n)).toLinearEquiv
    · have := flat i
      exact Module.Flat.of_linearEquiv (F.mapIso (r.complex.truncGEXIso n i hi)).toLinearEquiv
  · intro m
    obtain ⟨P, f, h⟩ := pseudo_of_resolution r m
    refine ⟨P, f ≫ b.inv ≫ a.hom, fun i hi => ?_⟩
    have := h i hi
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance

open HomologicalComplex

private noncomputable def tensorTests (X : CochainComplex (ModuleCat.{u} A) ℤ) :
    ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℤ where
  obj M := ((tensorRight M).mapHomologicalComplex (.up ℤ)).obj X
  map f := (((tensoringRight _).map f).mapHomologicalComplex (.up ℤ)).app X
  map_id M := HomologicalComplex.hom_ext _ _ fun i => MonoidalCategory.whiskerLeft_id (X.X i) M
  map_comp f g := HomologicalComplex.hom_ext _ _ fun i =>
    MonoidalCategory.whiskerLeft_comp (X.X i) f g

private instance tensorTests_zero (X : CochainComplex (ModuleCat.{u} A) ℤ) :
    (tensorTests X).PreservesZeroMorphisms where
  map_zero M N := HomologicalComplex.hom_ext _ _ fun i =>
    MonoidalPreadditive.whiskerLeft_zero (X := X.X i) (Y := M) (Z := N)

private noncomputable def tensorComparison {X Y : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : X ⟶ Y) : tensorTests X ⟶ tensorTests Y where
  app M := ((tensorRight M).mapHomologicalComplex (.up ℤ)).map f
  naturality _ _ g := HomologicalComplex.hom_ext _ _ fun i => whisker_exchange (f.f i) g

private lemma tests_exact (X : CochainComplex (ModuleCat.{u} A) ℤ)
    (h : ∀ i, Module.Flat A (X.X i)) (M : ModuleCat.{u} A) :
    ((ShortComplex.kernelSequence (Projective.π M)).map (tensorTests X)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  have := h i
  have hs : (ShortComplex.kernelSequence (Projective.π M)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) (by infer_instance)
      (inferInstanceAs (Epi (Projective.π M)))
  exact hs.map_of_exact (tensorLeft (X.X i))

-- Descend from the common upper bound using a projective presentation of each test module.
private lemma tensor_quasiIso {X Y : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : X ⟶ Y) [QuasiIso f] (hX : ∀ i, Module.Flat A (X.X i))
    (hY : ∀ i, Module.Flat A (Y.X i)) (b : ℤ)
    (hb : ∀ i, b < i → IsZero (X.X i) ∧ IsZero (Y.X i))
    (M : ModuleCat.{u} A) (i : ℤ) : QuasiIsoAt ((tensorComparison f).app M) i := by
  let H (N : ModuleCat.{u} A) (j : ℤ) := homologyMap ((tensorComparison f).app N) j
  have proj (N : ModuleCat.{u} A) (j : ℤ) : IsIso (H (Projective.over N) j) := by
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    change QuasiIsoAt (((tensorRight (Projective.over N)).mapHomologicalComplex (.up ℤ)).map f) j
    infer_instance
  have aux (k : ℕ) (j : ℤ) (hj : b < j + k) (N : ModuleCat.{u} A) : IsIso (H N j) := by
    induction k generalizing j N with
    | zero =>
      obtain ⟨hx, hy⟩ := hb j (by omega)
      apply (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      apply (quasiIsoAt_iff_exactAt ((tensorComparison f).app N) j
        (ShortComplex.exact_of_isZero_X₂ (((tensorTests X).obj N).sc j)
          ((tensorRight N).map_isZero hx))).mpr
      exact ShortComplex.exact_of_isZero_X₂ (((tensorTests Y).obj N).sc j)
        ((tensorRight N).map_isZero hy)
    | succ k ih =>
      have next (L : ModuleCat.{u} A) (q : ℤ) (hq : (ComplexShape.up ℤ).Rel j q) :
          IsIso (H L q) := by
        change j + 1 = q at hq
        exact ih q (by omega) L
      have ep (L : ModuleCat.{u} A) : Epi (H L j) := by
        apply HomologySequence.epi_homologyMap_τ₃
          ((ShortComplex.kernelSequence (Projective.π L)).mapNatTrans (tensorComparison f))
          (tests_exact X hX L) (tests_exact Y hY L) j
        · exact @IsIso.epi_of_iso _ _ _ _ _ (proj L j)
        · exact fun q hq => @IsIso.epi_of_iso _ _ _ _ _ (next _ q hq)
        · exact fun q _ => @IsIso.mono_of_iso _ _ _ _ _ (proj L q)
      apply HomologySequence.isIso_homologyMap_τ₃
        ((ShortComplex.kernelSequence (Projective.π N)).mapNatTrans (tensorComparison f))
        (tests_exact X hX N) (tests_exact Y hY N) j
      · exact ep _
      · exact proj N j
      · exact next _
      · exact fun q _ => @IsIso.mono_of_iso _ _ _ _ _ (proj N q)
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (aux (b - i + 1).toNat i (by omega) M)

private lemma canonical_of_resolution (α : A ⟶ B) (hf : RingHom.Flat α.hom)
    (P : RelativePerfectComplex α) (r : PseudoCoherentResolution B P.complex) :
    IsCanonicalRelativePerfect α hf P.complex := by
  let F : ModuleCat.{u} B ⥤ ModuleCat.{u} A := ModuleCat.restrictScalars α.hom
  let G := F.mapHomologicalComplex (.up ℤ)
  have := r.quasiIso
  refine ⟨r, P.lower, P.upper, fun M i hi => ?_⟩
  have h := tensor_quasiIso (G.map r.augmentation)
    (fun j => by have := r.projective j; exact flat_restrict α hf (r.complex.X j))
    P.flat (max r.upper P.upper)
    (fun j hj => ⟨F.map_isZero (r.above j (by omega)),
      F.map_isZero (P.outside j (.inr (by omega)))⟩) M i
  apply (exactAt_iff_isZero_homology (restrictedTensorComplex α r M) i).mp
  apply (quasiIsoAt_iff_exactAt' ((tensorComparison (G.map r.augmentation)).app M) i
    (ShortComplex.exact_of_isZero_X₂ _ ((F ⋙ tensorRight M).map_isZero (P.outside i hi)))).mp
  exact h

section Resolution

variable {B : CommRingCat.{u}}

open CochainComplex

private lemma hom_congr {M N : ModuleCat.{u} B} {f g : M ⟶ N} (h : f = g) (x : M) :
    f.hom x = g.hom x := by rw [h]

private lemma exactAt_elem (X : CochainComplex (ModuleCat.{u} B) ℤ) (i j k : ℤ)
    (hij : i + 1 = j) (hjk : j + 1 = k) :
    X.ExactAt j ↔ ∀ x : X.X j, (X.d j k).hom x = 0 → ∃ y : X.X i, (X.d i j).hom y = x := by
  rw [X.exactAt_iff' i j k (by simp; omega) (by simp; omega), ShortComplex.moduleCat_exact_iff]
  rfl

section Cone

variable {F G : CochainComplex (ModuleCat.{u} B) ℤ} (φ : F ⟶ G)

private lemma cone_fst_inl (p q : ℤ) (hpq : q + 1 = p) (x : F.X p) :
    ((mappingCone.fst φ).1.v q p hpq).hom (((mappingCone.inl φ).v p q (by omega)).hom x) = x := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    using hom_congr (mappingCone.inl_v_fst_v φ p q hpq) x

private lemma cone_snd_inl (p q : ℤ) (hpq : p + (-1) = q) (x : F.X p) :
    ((mappingCone.snd φ).v q q (add_zero q)).hom (((mappingCone.inl φ).v p q hpq).hom x) = 0 := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    using hom_congr (mappingCone.inl_v_snd_v φ p q hpq) x

private lemma cone_fst_inr (p q : ℤ) (hpq : p + 1 = q) (x : G.X p) :
    ((mappingCone.fst φ).1.v p q hpq).hom (((mappingCone.inr φ).f p).hom x) = 0 := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    using hom_congr (mappingCone.inr_f_fst_v φ p q hpq) x

private lemma cone_snd_inr (p : ℤ) (x : G.X p) :
    ((mappingCone.snd φ).v p p (add_zero p)).hom (((mappingCone.inr φ).f p).hom x) = x := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    using hom_congr (mappingCone.inr_f_snd_v φ p) x

private lemma cone_ext (p q : ℤ) (hpq : p + 1 = q) (c₁ c₂ : (mappingCone φ).X p)
    (h₁ : ((mappingCone.fst φ).1.v p q hpq).hom c₁ = ((mappingCone.fst φ).1.v p q hpq).hom c₂)
    (h₂ : ((mappingCone.snd φ).v p p (add_zero p)).hom c₁ =
      ((mappingCone.snd φ).v p p (add_zero p)).hom c₂) : c₁ = c₂ := by
  have e (c : (mappingCone φ).X p) := hom_congr (mappingCone.id_X φ p q hpq) c
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply] at e
  rw [← e c₁, ← e c₂, h₁, h₂]

private lemma cone_d_fst (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k)
    (c : (mappingCone φ).X i) :
    ((mappingCone.fst φ).1.v j k hjk).hom (((mappingCone φ).d i j).hom c) =
      -(F.d j k).hom (((mappingCone.fst φ).1.v i j hij).hom c) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply]
    using hom_congr (mappingCone.d_fst_v φ i j k hij hjk) c

private lemma cone_d_snd (i j : ℤ) (hij : i + 1 = j) (c : (mappingCone φ).X i) :
    ((mappingCone.snd φ).v j j (add_zero j)).hom (((mappingCone φ).d i j).hom c) =
      (φ.f j).hom (((mappingCone.fst φ).1.v i j hij).hom c) +
        (G.d i j).hom (((mappingCone.snd φ).v i i (add_zero i)).hom c) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply]
    using hom_congr (mappingCone.d_snd_v φ i j hij) c

private lemma cone_inj {i j k l : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) (hkl : k + 1 = l)
    (h : (mappingCone φ).ExactAt j) (x : F.X k) (g : G.X j) (hx : (F.d k l).hom x = 0)
    (hg : (φ.f k).hom x = (G.d j k).hom g) : ∃ y : F.X j, (F.d j k).hom y = x := by
  let c := ((mappingCone.inl φ).v k j (by omega)).hom x - ((mappingCone.inr φ).f j).hom g
  have hc1 : ((mappingCone.fst φ).1.v j k hjk).hom c = x := by
    simp [c, cone_fst_inl, cone_fst_inr]
  have hc2 : ((mappingCone.snd φ).v j j (add_zero j)).hom c = -g := by
    simp [c, cone_snd_inl, cone_snd_inr]
  have hdc : ((mappingCone φ).d j k).hom c = 0 := by
    apply cone_ext φ k l hkl
    · rw [cone_d_fst φ j k l hjk hkl, hc1, hx]
      simp
    · rw [cone_d_snd φ j k hjk, hc1, hc2, map_neg, hg]
      simp
  obtain ⟨c', hc'⟩ := (exactAt_elem _ i j k hij hjk).1 h c hdc
  refine ⟨-((mappingCone.fst φ).1.v i j hij).hom c', ?_⟩
  rw [map_neg, ← cone_d_fst φ i j k hij hjk, hc', hc1]

private lemma cone_surj {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k)
    (h : (mappingCone φ).ExactAt j) (g : G.X j) (hg : (G.d j k).hom g = 0) :
    ∃ (x : F.X j) (g' : G.X i), (F.d j k).hom x = 0 ∧ (φ.f j).hom x + (G.d i j).hom g' = g := by
  have hdc : ((mappingCone φ).d j k).hom (((mappingCone.inr φ).f j).hom g) = 0 := by
    have := hom_congr (mappingCone.inr_f_d φ j k) g
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, hg, map_zero]
  obtain ⟨c', hc'⟩ := (exactAt_elem _ i j k hij hjk).1 h _ hdc
  refine ⟨((mappingCone.fst φ).1.v i j hij).hom c',
    ((mappingCone.snd φ).v i i (add_zero i)).hom c', ?_, ?_⟩
  · have := cone_d_fst φ i j k hij hjk c'
    rw [hc', cone_fst_inr] at this
    exact neg_eq_zero.mp this.symm
  · rw [← cone_d_snd φ i j hij, hc', cone_snd_inr]

private lemma cone_exact_of {i j k l : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) (hkl : k + 1 = l)
    (hinj : ∀ (x : F.X k) (g : G.X j), (F.d k l).hom x = 0 → (φ.f k).hom x = (G.d j k).hom g →
      ∃ y : F.X j, (F.d j k).hom y = x)
    (hsurj : ∀ g : G.X j, (G.d j k).hom g = 0 →
      ∃ (x : F.X j) (g' : G.X i), (F.d j k).hom x = 0 ∧ (φ.f j).hom x + (G.d i j).hom g' = g) :
    (mappingCone φ).ExactAt j := by
  rw [exactAt_elem _ i j k hij hjk]
  intro c hc
  set x := ((mappingCone.fst φ).1.v j k hjk).hom c
  set g := ((mappingCone.snd φ).v j j (add_zero j)).hom c
  have h1 := cone_d_fst φ j k l hjk hkl c
  have h2 := cone_d_snd φ j k hjk c
  rw [hc, map_zero] at h1 h2
  obtain ⟨y, hy⟩ := hinj x (-g) (neg_eq_zero.mp h1.symm) (by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h2.symm)
  have hcomm := hom_congr (φ.comm j k) y
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  obtain ⟨x', g', hx', hg'⟩ := hsurj (g + (φ.f j).hom y) (by
    rw [map_add, hcomm, hy, add_comm]
    exact h2.symm)
  refine ⟨((mappingCone.inl φ).v j i (by omega)).hom (x' - y) +
    ((mappingCone.inr φ).f i).hom g', ?_⟩
  apply cone_ext φ j k hjk
  · rw [cone_d_fst φ i j k hij hjk]
    simp [cone_fst_inl, cone_fst_inr, hx', hy, x]
  · rw [cone_d_snd φ i j hij]
    simp only [map_add, map_sub, cone_fst_inl, cone_fst_inr, cone_snd_inl,
      cone_snd_inr, add_zero, sub_self, zero_add]
    rw [show (φ.f j).hom x' = g + (φ.f j).hom y - (G.d i j).hom g' from eq_sub_of_add_eq hg']
    abel

end Cone

section Homology

private lemma epi_derived_iff {P R : CochainComplex (ModuleCat.{u} B) ℤ} (g : P ⟶ R) (n : ℤ) :
    Epi ((DerivedCategory.homologyFunctor _ n).map (DerivedCategory.Q.map g)) ↔
      Epi (HomologicalComplex.homologyMap g n) :=
  (MorphismProperty.epimorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk ((DerivedCategory.homologyFunctorFactors _ n).app P)
      ((DerivedCategory.homologyFunctorFactors _ n).app R)
      (DerivedCategory.homologyFunctorFactors_hom_naturality g n).symm)

private lemma mono_derived_iff {P R : CochainComplex (ModuleCat.{u} B) ℤ} (g : P ⟶ R) (n : ℤ) :
    Mono ((DerivedCategory.homologyFunctor _ n).map (DerivedCategory.Q.map g)) ↔
      Mono (HomologicalComplex.homologyMap g n) :=
  (MorphismProperty.monomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk ((DerivedCategory.homologyFunctorFactors _ n).app P)
      ((DerivedCategory.homologyFunctorFactors _ n).app R)
      (DerivedCategory.homologyFunctorFactors_hom_naturality g n).symm)

private lemma cone_exactAt_iff {F G : CochainComplex (ModuleCat.{u} B) ℤ} (φ : F ⟶ G) (j : ℤ) :
    (mappingCone φ).ExactAt j ↔
      Epi (HomologicalComplex.homologyMap φ j) ∧
        Mono (HomologicalComplex.homologyMap φ (j + 1)) := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished φ
  have h1 : Epi ((DerivedCategory.homologyFunctor _ j).map (DerivedCategory.Q.map φ)) ↔
      (DerivedCategory.homologyFunctor _ j).map (DerivedCategory.Q.map (mappingCone.inr φ)) = 0 :=
    DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT j
  have h2 := DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT j (j + 1) rfl
  have hE := DerivedCategory.HomologySequence.exact₃ _ hT j (j + 1) rfl
  rw [← epi_derived_iff, ← mono_derived_iff, h1]
  erw [h2]
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have e := (DerivedCategory.homologyFunctorFactors _ j).app (mappingCone φ)
  constructor
  · intro hz
    have hz' : IsZero ((DerivedCategory.homologyFunctor _ j).obj
        (DerivedCategory.Q.obj (mappingCone φ))) := e.isZero_iff.mpr hz
    exact ⟨hz'.eq_of_tgt _ _, hz'.eq_of_src _ _⟩
  · rintro ⟨h1, h2⟩
    exact e.isZero_iff.mp (hE.isZero_of_both_zeros h1 h2)

end Homology

private lemma ker_retract {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module B M] [Module B N] [Module B P] (f : M →ₗ[B] N) (g : N →ₗ[B] P)
    (hfg : LinearMap.range f = LinearMap.ker g) [Module.Projective B (LinearMap.ker g)] :
    ∃ r : M →ₗ[B] LinearMap.ker f, r ∘ₗ (LinearMap.ker f).subtype = LinearMap.id := by
  let f' : M →ₗ[B] LinearMap.ker g :=
    LinearMap.codRestrict (LinearMap.ker g) f (fun x => hfg ▸ LinearMap.mem_range_self f x)
  have hf' : Function.Surjective f' := by
    rintro ⟨y, hy⟩
    rw [← hfg] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f' LinearMap.id hf'
  refine ⟨LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - s ∘ₗ f') (fun x => ?_), ?_⟩
  · simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      map_sub]
    change f x - (f' (s (f' x)) : N) = 0
    rw [show f' (s (f' x)) = f' x from LinearMap.congr_fun hs (f' x)]
    exact sub_self _
  · refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    have : f' x = 0 := Subtype.ext hx
    simp [this]

private lemma ker_finite_of_exact (X : CochainComplex (ModuleCat.{u} B) ℤ) (n t : ℤ)
    (hproj : ∀ j, Module.Projective B (X.X j)) (hfin : ∀ j, Module.Finite B (X.X j))
    (htop : ∀ j, t < j → IsZero (X.X j)) (hex : ∀ j, n ≤ j → X.ExactAt j) :
    Module.Finite B (LinearMap.ker (X.d (n - 1) n).hom) := by
  have range_eq (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (h : X.ExactAt j) :
      LinearMap.range (X.d i j).hom = LinearMap.ker (X.d j k).hom := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have := hom_congr (X.d_comp_d i j k) y
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at this
      exact this
    · intro x hx
      exact (exactAt_elem X i j k hij hjk).1 h x hx
  have key : ∀ j ≤ max t n, n ≤ j → Module.Projective B (LinearMap.ker (X.d j (j + 1)).hom) := by
    intro j hj
    induction j, hj using Int.leInductionDown with
    | base =>
      intro _
      have : Subsingleton (X.X (max t n + 1)) :=
        ModuleCat.isZero_iff_subsingleton.mp (htop _ (by omega))
      have : LinearMap.ker (X.d (max t n) (max t n + 1)).hom = ⊤ :=
        LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)
      rw [this]
      exact Module.Projective.of_equiv Submodule.topEquiv.symm
    | pred j hj ih =>
      intro hn
      have := ih (by omega)
      have hr := range_eq (j - 1) j (j + 1) (by omega) rfl (hex j (by omega))
      obtain ⟨r, hr'⟩ := ker_retract _ _ hr
      have := hproj (j - 1)
      have : j - 1 + 1 = j := by omega
      rw [this]
      exact Module.Projective.of_split _ r hr'
  have := key n (le_max_right _ _) le_rfl
  have hr := range_eq (n - 1) n (n + 1) (by omega) rfl (hex n le_rfl)
  obtain ⟨r, hr'⟩ := ker_retract _ _ hr
  have := hfin (n - 1)
  exact Module.Finite.of_surjective r (fun x => ⟨x, by simpa using LinearMap.congr_fun hr' x⟩)

private lemma approx {K : CochainComplex (ModuleCat.{u} B) ℤ} (hK : IsPseudoCoherentComplex B K)
    (m : ℤ) : ∃ (P : StrictPerfectComplex B) (β : P.complex ⟶ K),
      ∀ i, m ≤ i → IsIso (HomologicalComplex.homologyMap β i) := by
  obtain ⟨P, a, ha⟩ := hK m
  have : P.complex.IsStrictlyLE P.upper :=
    (P.complex.isStrictlyLE_iff _).2 fun i hi => P.outside i (.inr hi)
  have : ∀ n, Projective (P.complex.X n) := fun n => by
    have := P.projective n
    exact ModuleCat.projective_of_categoryTheory_projective _
  have := CochainComplex.isKProjective_of_projective P.complex P.upper
  let q := HomotopyCategory.quotient (ModuleCat.{u} B) (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)
  obtain ⟨b, hb⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P.complex (q.obj K)).2
    (e.hom.app P.complex ≫ a ≫ e.inv.app K)
  obtain ⟨β, rfl⟩ := q.map_surjective b
  have hβ : DerivedCategory.Q.map β = a := by
    have h := e.hom.naturality β
    rw [Functor.comp_map, hb, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id] at h
    exact ((cancel_epi _).1 h).symm
  refine ⟨P, β, fun i hi => ?_⟩
  change IsIso ((HomologicalComplex.homologyFunctor _ _ i).map β)
  rw [← NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ i)]
  change IsIso ((DerivedCategory.homologyFunctor _ i).map (DerivedCategory.Q.map β))
  rw [hβ]
  exact ha i hi

private lemma quotient_map_eq_zero {G X : CochainComplex (ModuleCat.{u} B) ℤ} [G.IsKProjective]
    (n : ℤ) (hG : ∀ j < n, IsZero (G.X j)) (hX : ∀ j, n ≤ j → X.ExactAt j) (φ : G ⟶ X) :
    (HomotopyCategory.quotient _ _).map φ = 0 := by
  have : X.IsLE (n - 1) := (X.isLE_iff (n - 1)).2 fun i hi => hX i (by omega)
  have : QuasiIso (X.ιTruncLE (n - 1)) := (X.quasiIso_ιTruncLE_iff (n - 1)).2 this
  let q := HomotopyCategory.quotient (ModuleCat.{u} B) (ComplexShape.up ℤ)
  have hiso : IsIso (DerivedCategory.Qh.map (q.map (X.ιTruncLE (n - 1)))) := by
    rw [← Functor.comp_map, NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso _)]
    infer_instance
  obtain ⟨b, hb⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective G (q.obj (X.truncLE (n - 1)))).2
      (DerivedCategory.Qh.map (q.map φ) ≫
        inv (DerivedCategory.Qh.map (q.map (X.ιTruncLE (n - 1)))))
  obtain ⟨ψ, rfl⟩ := q.map_surjective b
  have hψ : ψ = 0 := by
    ext j : 1
    by_cases hj : j < n
    · exact (hG j hj).eq_of_src _ _
    · exact ((X.truncLE (n - 1)).isZero_of_isStrictlyLE (n - 1) j (by omega)).eq_of_tgt _ _
  subst hψ
  apply (CochainComplex.IsKProjective.Qh_map_bijective G (q.obj X)).1
  rw [Functor.map_zero, Functor.map_zero] at hb
  rw [Functor.map_zero,
    ← cancel_mono (inv (DerivedCategory.Qh.map (q.map (X.ιTruncLE (n - 1))))), ← hb, zero_comp]

private lemma lift_through {G P K : CochainComplex (ModuleCat.{u} B) ℤ} [G.IsKProjective]
    (n : ℤ) (hG : ∀ j < n, IsZero (G.X j)) (β : P ⟶ K)
    (hβ : ∀ j, n - 1 ≤ j → IsIso (HomologicalComplex.homologyMap β j)) (α : G ⟶ K) :
    ∃ δ : G ⟶ P, Nonempty (Homotopy (δ ≫ β) α) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u} B) (ComplexShape.up ℤ)
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished β
  have hz : q.map (α ≫ mappingCone.inr β) = 0 := by
    refine quotient_map_eq_zero n hG (fun j hj => (cone_exactAt_iff β j).2 ⟨?_, ?_⟩) _
    · have := hβ j (by omega)
      infer_instance
    · have := hβ (j + 1) (by omega)
      infer_instance
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hT (q.map α) (by
    rw [← hz, Functor.map_comp]
    rfl)
  obtain ⟨δ, rfl⟩ := q.map_surjective g
  exact ⟨δ, ⟨HomotopyCategory.homotopyOfEq _ _ (by rw [Functor.map_comp]; exact hg.symm)⟩⟩

private lemma cone_terms {F G : CochainComplex (ModuleCat.{u} B) ℤ} (φ : F ⟶ G)
    (hFp : ∀ j, Module.Projective B (F.X j)) (hFf : ∀ j, Module.Finite B (F.X j))
    (hGp : ∀ j, Module.Projective B (G.X j)) (hGf : ∀ j, Module.Finite B (G.X j)) (j : ℤ) :
    Module.Projective B ((mappingCone φ).X j) ∧ Module.Finite B ((mappingCone φ).X j) := by
  have := hFp (j + 1)
  have := hFf (j + 1)
  have := hGp j
  have := hGf j
  let i : (mappingCone φ).X j →ₗ[B] F.X (j + 1) × G.X j :=
    LinearMap.prod ((mappingCone.fst φ).1.v j (j + 1) rfl).hom
      ((mappingCone.snd φ).v j j (add_zero j)).hom
  let r : F.X (j + 1) × G.X j →ₗ[B] (mappingCone φ).X j :=
    LinearMap.coprod ((mappingCone.inl φ).v (j + 1) j (by omega)).hom
      ((mappingCone.inr φ).f j).hom
  have hri : r ∘ₗ i = LinearMap.id := by
    ext c
    have e := hom_congr (mappingCone.id_X φ j (j + 1) rfl) c
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at e
    simpa [i, r] using e
  exact ⟨Module.Projective.of_split i r hri,
    Module.Finite.of_surjective r (fun c => ⟨i c, by simpa using LinearMap.congr_fun hri c⟩)⟩

/-- The submodule of pairs `(z, y)` with `d z = 0` and `a z = dK y`. -/
private def Wgen {X Y P Q : ModuleCat.{u} B} (d : X ⟶ Y) (a : X ⟶ Q) (dK : P ⟶ Q) :
    Submodule B (X × P) :=
  LinearMap.ker (LinearMap.prod (d.hom ∘ₗ LinearMap.fst B X P)
    (a.hom ∘ₗ LinearMap.fst B X P - dK.hom ∘ₗ LinearMap.snd B X P))

private lemma mem_Wgen {X Y P Q : ModuleCat.{u} B} (d : X ⟶ Y) (a : X ⟶ Q) (dK : P ⟶ Q)
    (p : X × P) : p ∈ Wgen d a dK ↔ d.hom p.1 = 0 ∧ a.hom p.1 = dK.hom p.2 := by
  simp [Wgen, sub_eq_zero]

private lemma W_fg {K G : CochainComplex (ModuleCat.{u} B) ℤ} (hK : IsPseudoCoherentComplex B K)
    (hKf : ∀ j, Module.Finite B (K.X j)) [G.IsKProjective] (n t : ℤ)
    (hG : ∀ j < n, IsZero (G.X j)) (hGt : ∀ j, t < j → IsZero (G.X j))
    (hGp : ∀ j, Module.Projective B (G.X j)) (hGf : ∀ j, Module.Finite B (G.X j))
    (α : G ⟶ K) (hα : ∀ j, n ≤ j → (mappingCone α).ExactAt j) :
    (Wgen (G.d n (n + 1)) (α.f n) (K.d (n - 1) n)).FG := by
  obtain ⟨P, β, hβ⟩ := approx hK (n - 1)
  obtain ⟨δ, ⟨h⟩⟩ := lift_through n hG β hβ α
  have hH (j : ℤ) : HomologicalComplex.homologyMap α j =
      HomologicalComplex.homologyMap δ j ≫ HomologicalComplex.homologyMap β j := by
    rw [← HomologicalComplex.homologyMap_comp, h.homologyMap_eq]
  have hδ (j : ℤ) (hj : n ≤ j) : (mappingCone δ).ExactAt j := by
    obtain ⟨h1, h2⟩ := (cone_exactAt_iff α j).1 (hα j hj)
    have := hβ j (by omega)
    have := hβ (j + 1) (by omega)
    rw [hH] at h1 h2
    refine (cone_exactAt_iff δ j).2 ⟨?_, mono_of_mono _ (HomologicalComplex.homologyMap β (j + 1))⟩
    have e : HomologicalComplex.homologyMap δ j = (HomologicalComplex.homologyMap δ j ≫
        HomologicalComplex.homologyMap β j) ≫ inv (HomologicalComplex.homologyMap β j) := by
      simp
    rw [e]
    infer_instance
  have hfin := ker_finite_of_exact (mappingCone δ) n (max t P.upper)
    (fun j => (cone_terms δ hGp hGf P.projective P.finite j).1)
    (fun j => (cone_terms δ hGp hGf P.projective P.finite j).2)
    (fun j hj => (mappingCone.isZero_X_iff δ j).2
      ⟨hGt _ (by omega), P.outside j (.inr (by omega))⟩) hδ
  have hβc : (mappingCone β).ExactAt (n - 1) := by
    refine (cone_exactAt_iff β (n - 1)).2 ⟨?_, ?_⟩
    · have := hβ (n - 1) le_rfl
      infer_instance
    · have := hβ (n - 1 + 1) (by omega)
      infer_instance
  have hKf2 := hKf (n - 2)
  let S := LinearMap.ker ((mappingCone δ).d (n - 1) n).hom
  let fL := ((mappingCone.fst δ).1.v (n - 1) n (by omega)).hom ∘ₗ S.subtype
  let sL := ((mappingCone.snd δ).v (n - 1) (n - 1) (add_zero _)).hom ∘ₗ S.subtype
  let Ψ : S × K.X (n - 2) →ₗ[B] G.X n × K.X (n - 1) :=
    LinearMap.prod (fL ∘ₗ LinearMap.fst B S _)
      (-(β.f (n - 1)).hom ∘ₗ sL ∘ₗ LinearMap.fst B S _ -
        (h.hom n (n - 1)).hom ∘ₗ fL ∘ₗ LinearMap.fst B S _ +
          (K.d (n - 2) (n - 1)).hom ∘ₗ LinearMap.snd B S _)
  -- the homotopy relation on cycles of `G` in degree `n`
  have hom_rel (z : G.X n) (hz : (G.d n (n + 1)).hom z = 0) :
      (β.f n).hom ((δ.f n).hom z) =
        (K.d (n - 1) n).hom ((h.hom n (n - 1)).hom z) + (α.f n).hom z := by
    have := hom_congr (h.comm n) z
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)] at this
    simpa [hz] using this
  -- cycle conditions in the cone of `δ`
  have cyc (c : (mappingCone δ).X (n - 1)) (hc : ((mappingCone δ).d (n - 1) n).hom c = 0) :
      (G.d n (n + 1)).hom (((mappingCone.fst δ).1.v (n - 1) n (by omega)).hom c) = 0 ∧
        (δ.f n).hom (((mappingCone.fst δ).1.v (n - 1) n (by omega)).hom c) +
          (P.complex.d (n - 1) n).hom
            (((mappingCone.snd δ).v (n - 1) (n - 1) (add_zero _)).hom c) = 0 := by
    have h1 := cone_d_fst δ (n - 1) n (n + 1) (by omega) rfl c
    have h2 := cone_d_snd δ (n - 1) n (by omega) c
    rw [hc, map_zero] at h1 h2
    exact ⟨neg_eq_zero.mp h1.symm, h2.symm⟩
  have hΨ (c : (mappingCone δ).X (n - 1)) (hc : c ∈ S) (k'' : K.X (n - 2)) :
      Ψ (⟨c, hc⟩, k'') = (((mappingCone.fst δ).1.v (n - 1) n (by omega)).hom c,
        -(β.f (n - 1)).hom (((mappingCone.snd δ).v (n - 1) (n - 1) (add_zero _)).hom c) -
          (h.hom n (n - 1)).hom (((mappingCone.fst δ).1.v (n - 1) n (by omega)).hom c) +
            (K.d (n - 2) (n - 1)).hom k'') := rfl
  suffices hW : Wgen (G.d n (n + 1)) (α.f n) (K.d (n - 1) n) = LinearMap.range Ψ by
    rw [hW, LinearMap.range_eq_map]
    exact (Module.finite_def.1 inferInstance).map Ψ
  apply le_antisymm
  · rintro ⟨z, k⟩ hzk
    rw [mem_Wgen] at hzk
    obtain ⟨hz, hk⟩ := hzk
    have hdz : (P.complex.d n (n + 1)).hom ((δ.f n).hom z) = 0 := by
      have := hom_congr (δ.comm n (n + 1)) z
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
      rw [this, hz, map_zero]
    obtain ⟨y0, hy0⟩ := cone_inj β (i := n - 2) (j := n - 1) (k := n) (l := n + 1) (by omega)
      (by omega) rfl hβc ((δ.f n).hom z) ((h.hom n (n - 1)).hom z + k) hdz (by
        rw [hom_rel z hz, map_add, hk])
    obtain ⟨e, he_def⟩ : ∃ e, e = k + (h.hom n (n - 1)).hom z - (β.f (n - 1)).hom y0 :=
      ⟨_, rfl⟩
    have hc0 := hom_congr (β.comm (n - 1) n) y0
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc0
    have he : (K.d (n - 1) n).hom e = 0 := by
      rw [he_def, map_sub, map_add, hc0, hy0, hom_rel z hz, hk]
      abel
    obtain ⟨x1, g', hx1, hg'⟩ := cone_surj β (i := n - 2) (j := n - 1) (k := n) (by omega)
      (by omega) hβc e he
    let c : (mappingCone δ).X (n - 1) :=
      ((mappingCone.inl δ).v n (n - 1) (by omega)).hom z -
        ((mappingCone.inr δ).f (n - 1)).hom (y0 + x1)
    have hcf : ((mappingCone.fst δ).1.v (n - 1) n (by omega)).hom c = z := by
      simp [c, cone_fst_inl, cone_fst_inr]
    have hcs : ((mappingCone.snd δ).v (n - 1) (n - 1) (add_zero _)).hom c = -(y0 + x1) := by
      simp [c, cone_snd_inl, cone_snd_inr]
    have hc : c ∈ S := by
      change ((mappingCone δ).d (n - 1) n).hom c = 0
      apply cone_ext δ n (n + 1) rfl
      · rw [cone_d_fst δ (n - 1) n (n + 1) (by omega) rfl, hcf, hz]
        simp
      · rw [cone_d_snd δ (n - 1) n (by omega), hcf, hcs, map_neg, map_add, hy0, hx1]
        simp
    refine ⟨(⟨c, hc⟩, g'), ?_⟩
    have hg2 : (K.d (n - 2) (n - 1)).hom g' = e - (β.f (n - 1)).hom x1 := by
      rw [← hg']
      abel
    rw [hΨ, hcf, hcs, hg2, he_def]
    ext
    · rfl
    · simp only [map_neg, map_add, neg_neg]
      abel
  · rintro _ ⟨⟨⟨c, hc⟩, k''⟩, rfl⟩
    obtain ⟨hz, hq⟩ := cyc c hc
    rw [hΨ, mem_Wgen]
    refine ⟨hz, ?_⟩
    have hbq := hom_congr (β.comm (n - 1) n)
      (((mappingCone.snd δ).v (n - 1) (n - 1) (add_zero _)).hom c)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hbq
    have hdd := hom_congr (K.d_comp_d (n - 2) (n - 1) n) k''
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hdd
    dsimp only
    rw [map_add, map_sub, map_neg, hdd, hbq, (neg_eq_of_add_eq_zero_right hq).symm, map_neg,
      hom_rel _ hz]
    abel

section Construction

variable (K : CochainComplex (ModuleCat.{u} B) ℤ) (t : ℤ)

/-- One step of the construction: the newest module, the previous one, the differential and the
augmentation. -/
private structure St (k : ℕ) where
  X : ModuleCat.{u} B
  Y : ModuleCat.{u} B
  d : X ⟶ Y
  a : X ⟶ K.X (t - k)

/-- A finite family of generators of a finitely generated submodule (or nothing otherwise). -/
private noncomputable def gens {M : Type u} [AddCommGroup M] [Module B M] (W : Submodule B M) :
    Σ r : ℕ, (Fin r → B) →ₗ[B] W := by
  classical
  exact if h : W.FG then
    haveI := Module.Finite.iff_fg.2 h
    ⟨_, (Module.Finite.exists_fin' B W).choose_spec.choose⟩
  else ⟨0, 0⟩

private lemma gens_surj {M : Type u} [AddCommGroup M] [Module B M] (W : Submodule B M)
    (h : W.FG) : Function.Surjective (gens W).2 := by
  unfold gens
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have := Module.Finite.iff_fg.2 h
  exact (Module.Finite.exists_fin' B W).choose_spec.choose_spec

/-- The generating map of a submodule. -/
private noncomputable def genMap {M : Type u} [AddCommGroup M] [Module B M] (W : Submodule B M) :
    (Fin (gens W).1 → B) →ₗ[B] M :=
  W.subtype ∘ₗ (gens W).2

/-- The submodule whose generators give the next module of the construction. -/
private noncomputable def stW (k : ℕ) (s : St K t k) : Submodule B (s.X × K.X (t - ↑(k + 1))) :=
  Wgen s.d s.a (K.d (t - ↑(k + 1)) (t - ↑k))

private noncomputable def stStep (k : ℕ) (s : St K t k) : St K t (k + 1) where
  X := ModuleCat.of B (Fin (gens (stW K t k s)).1 → B)
  Y := s.X
  d := ModuleCat.ofHom (LinearMap.fst B s.X (K.X (t - ↑(k + 1))) ∘ₗ genMap (stW K t k s))
  a := ModuleCat.ofHom (LinearMap.snd B s.X (K.X (t - ↑(k + 1))) ∘ₗ genMap (stW K t k s))

private noncomputable def stBase : St K t 0 where
  X := ModuleCat.of B (Fin 0 → B)
  Y := ModuleCat.of B (Fin 0 → B)
  d := 0
  a := 0

private noncomputable def stages : (k : ℕ) → St K t k
  | 0 => stBase K t
  | k + 1 => stStep K t k (stages k)

private noncomputable def Wst (m : ℕ) : Submodule B ((stages K t m).X × K.X (t - ↑(m + 1))) :=
  stW K t m (stages K t m)

private lemma stages_fin (m : ℕ) :
    Module.Finite B (stages K t m).X ∧ Module.Projective B (stages K t m).X := by
  cases m with
  | zero => exact ⟨inferInstanceAs (Module.Finite B (Fin 0 → B)),
      inferInstanceAs (Module.Projective B (Fin 0 → B))⟩
  | succ m => exact ⟨inferInstanceAs (Module.Finite B (Fin (gens (Wst K t m)).1 → B)),
      inferInstanceAs (Module.Projective B (Fin (gens (Wst K t m)).1 → B))⟩

private lemma stages_zero_subsingleton : Subsingleton (stages K t 0).X :=
  inferInstanceAs (Subsingleton (Fin 0 → B))

private lemma step_mem (m : ℕ) (x : (stages K t (m + 1)).X) :
    (((stages K t (m + 1)).d.hom x, (stages K t (m + 1)).a.hom x) :
      (stages K t m).X × K.X (t - ↑(m + 1))) ∈ Wst K t m :=
  ((gens (Wst K t m)).2 x).2

private lemma step_surj (m : ℕ) (h : (Wst K t m).FG) (p : (stages K t m).X × K.X (t - ↑(m + 1)))
    (hp : p ∈ Wst K t m) : ∃ x : (stages K t (m + 1)).X,
      (stages K t (m + 1)).d.hom x = p.1 ∧ (stages K t (m + 1)).a.hom x = p.2 := by
  obtain ⟨x, hx⟩ := gens_surj _ h ⟨p, hp⟩
  exact ⟨x, congrArg (fun q : Wst K t m => q.1.1) hx, congrArg (fun q : Wst K t m => q.1.2) hx⟩

private noncomputable def dZ (a b : ℕ) : (stages K t a).X ⟶ (stages K t b).X :=
  if h : a = b + 1 then eqToHom (by rw [h]) ≫ (stages K t (b + 1)).d else 0

private lemma dZ_succ (b : ℕ) : dZ K t (b + 1) b = (stages K t (b + 1)).d := by
  simp only [dZ, ↓reduceDIte, eqToHom_refl]
  exact Category.id_comp _

private lemma dZ_comp (a b c : ℕ) : dZ K t a b ≫ dZ K t b c = 0 := by
  by_cases h1 : a = b + 1
  · by_cases h2 : b = c + 1
    · subst h1 h2
      rw [dZ_succ, dZ_succ]
      ext x
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
      exact ((mem_Wgen _ _ _ _).1 (step_mem K t (c + 1) x)).1
    · simp [dZ, h2]
  · simp [dZ, h1]

private noncomputable def aN (a : ℕ) (j : ℤ) : (stages K t a).X ⟶ K.X j :=
  if h : t - (a : ℤ) = j then (stages K t a).a ≫ eqToHom (congrArg K.X h) else 0

private lemma aN_eq (a : ℕ) : aN K t a (t - a) = (stages K t a).a := by
  simp [aN]

private lemma comm_gen (a b : ℕ) (i j : ℤ) (hab : a = b + 1) (hi : t - ↑a = i)
    (hj : t - ↑b = j) : dZ K t a b ≫ aN K t b j = aN K t a i ≫ K.d i j := by
  subst hab hi hj
  rw [dZ_succ, aN_eq, aN_eq]
  ext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact ((mem_Wgen _ _ _ _).1 (step_mem K t b x)).2

/-- The resolving complex. -/
private noncomputable def resF : CochainComplex (ModuleCat.{u} B) ℤ :=
  CochainComplex.of (fun j => (stages K t (t - j).toNat).X)
    (fun j => dZ K t (t - j).toNat (t - (j + 1)).toNat) (fun _ => dZ_comp K t _ _ _)

private lemma resF_d (j : ℤ) :
    (resF K t).d j (j + 1) = dZ K t (t - j).toNat (t - (j + 1)).toNat :=
  CochainComplex.of_d (fun j => (stages K t (t - j).toNat).X)
    (fun j => dZ K t (t - j).toNat (t - (j + 1)).toNat) j

private lemma resF_zero (j : ℤ) (hj : t ≤ j) : IsZero ((resF K t).X j) := by
  change IsZero (stages K t (t - j).toNat).X
  rw [show (t - j).toNat = 0 by omega]
  have := stages_zero_subsingleton K t
  exact ModuleCat.isZero_of_subsingleton _

variable {K t}

/-- The augmentation of the resolving complex. -/
private noncomputable def resα (ht : ∀ j, t ≤ j → IsZero (K.X j)) : resF K t ⟶ K where
  f j := aN K t (t - j).toNat j
  comm' i j hij := by
    change i + 1 = j at hij
    subst hij
    rw [resF_d]
    by_cases hi : i < t
    · exact (comm_gen K t _ _ i (i + 1) (by omega) (by omega) (by omega)).symm
    · exact (ht (i + 1) (by omega)).eq_of_tgt _ _

private lemma surj_gen (a c : ℕ) (j k : ℤ) (hac : a = c + 1) (hj : t - ↑a = j) (hk : t - ↑c = k)
    (hfg : (Wst K t c).FG) (g : K.X j) (hg : (K.d j k).hom g = 0) :
    ∃ x : (stages K t a).X, (dZ K t a c).hom x = 0 ∧ (aN K t a j).hom x = g := by
  subst hac hj hk
  obtain ⟨x, hx1, hx2⟩ := step_surj K t c hfg (0, g)
    ((mem_Wgen _ _ _ _).2 ⟨map_zero _, (map_zero _).trans hg.symm⟩)
  refine ⟨x, ?_, ?_⟩
  · rw [dZ_succ]
    exact hx1
  · rw [aN_eq]
    exact hx2

private lemma inj_gen (a c b : ℕ) (j k : ℤ) (hac : a = c + 1) (hcb : c = b + 1)
    (hj : t - ↑a = j) (hk : t - ↑c = k) (hfg : (Wst K t c).FG) (x : (stages K t c).X)
    (g : K.X j) (hx : (dZ K t c b).hom x = 0) (hxg : (aN K t c k).hom x = (K.d j k).hom g) :
    ∃ y : (stages K t a).X, (dZ K t a c).hom y = x := by
  subst hcb
  subst hac hj hk
  rw [dZ_succ] at hx
  rw [aN_eq] at hxg
  obtain ⟨y, hy1, -⟩ := step_surj K t (b + 1) hfg (x, g) ((mem_Wgen _ _ _ _).2 ⟨hx, hxg⟩)
  exact ⟨y, by rw [dZ_succ]; exact hy1⟩

variable (ht : ∀ j, t ≤ j → IsZero (K.X j))
include ht

private lemma surjF (j : ℤ) (hfg : j < t → (Wst K t (t - (j + 1)).toNat).FG) (g : K.X j)
    (hg : (K.d j (j + 1)).hom g = 0) : ∃ x : (resF K t).X j,
      ((resF K t).d j (j + 1)).hom x = 0 ∧ ((resα ht).f j).hom x = g := by
  by_cases hj : j < t
  · rw [resF_d]
    exact surj_gen _ _ j (j + 1) (by omega) (by omega) (by omega) (hfg hj) g hg
  · have := ModuleCat.isZero_iff_subsingleton.mp (ht j (by omega))
    exact ⟨0, map_zero _, Subsingleton.elim _ _⟩

private lemma injF (j : ℤ) (hfg : j + 1 < t → (Wst K t (t - (j + 1)).toNat).FG)
    (x : (resF K t).X (j + 1)) (g : K.X j) (hx : ((resF K t).d (j + 1) (j + 1 + 1)).hom x = 0)
    (hxg : ((resα ht).f (j + 1)).hom x = (K.d j (j + 1)).hom g) :
    ∃ y : (resF K t).X j, ((resF K t).d j (j + 1)).hom y = x := by
  by_cases hj : j + 1 < t
  · rw [resF_d] at hx ⊢
    exact inj_gen _ _ (t - (j + 1 + 1)).toNat j (j + 1) (by omega) (by omega) (by omega)
      (by omega) (hfg hj) x g hx hxg
  · have := ModuleCat.isZero_iff_subsingleton.mp (resF_zero K t (j + 1) (by omega))
    exact ⟨0, Subsingleton.elim _ _⟩

private lemma coneF (j : ℤ) (hfg : j < t → (Wst K t (t - (j + 1)).toNat).FG) :
    (mappingCone (resα ht)).ExactAt j :=
  cone_exact_of (resα ht) (i := j - 1) (j := j) (k := j + 1) (l := j + 1 + 1) (by omega) rfl rfl
    (fun x g hx hxg => injF ht j (fun h => hfg (by omega)) x g hx hxg)
    (fun g hg => by
      obtain ⟨x, hx, hxg⟩ := surjF ht j hfg g hg
      exact ⟨x, 0, hx, by rw [map_zero, add_zero, hxg]⟩)

omit ht in
private lemma W_transfer (a b : ℕ) (i j : ℤ) (hi : t - ↑(a + 1) = i) (hj : t - ↑a = j)
    (hab : a = b + 1 ∨ a = 0) (h : (Wgen (dZ K t a b) (aN K t a j) (K.d i j)).FG) :
    (Wst K t a).FG := by
  subst hi hj
  have hd (x : (stages K t a).X) : (dZ K t a b).hom x = 0 ↔ (stages K t a).d.hom x = 0 := by
    rcases hab with rfl | rfl
    · rw [dZ_succ]
      exact Iff.rfl
    · have := stages_zero_subsingleton K t
      rw [Subsingleton.elim x 0]
      simp
  have : Wst K t a = Wgen (dZ K t a b) (aN K t a (t - ↑a)) (K.d (t - ↑(a + 1)) (t - ↑a)) := by
    ext p
    rw [Wst, stW, mem_Wgen, mem_Wgen, hd, aN_eq]
  rw [this]
  exact h

private lemma all_fg (hK : IsPseudoCoherentComplex B K) (hKf : ∀ j, Module.Finite B (K.X j)) :
    ∀ m, (Wst K t m).FG := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  set n : ℤ := t - m with hn
  let e := ComplexShape.embeddingUpIntGE n
  let G := (resF K t).stupidTrunc e
  let ι := (resF K t).ιStupidTrunc e
  have isoι (j : ℤ) (hj : n ≤ j) : IsIso (ι.f j) :=
    (resF K t).isIso_ιStupidTrunc_f e (i := (j - n).toNat) (by
      change n + ((j - n).toNat : ℤ) = j
      omega)
  have zeroG (j : ℤ) (hj : j < n) : IsZero (G.X j) :=
    (resF K t).isZero_stupidTrunc_X e j (fun i => by change n + (i : ℤ) ≠ j; omega)
  have ιinj (j : ℤ) (hj : n ≤ j) : Function.Injective (ι.f j).hom := by
    have := isoι j hj
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  have ιsurj (j : ℤ) (hj : n ≤ j) : Function.Surjective (ι.f j).hom := by
    have := isoι j hj
    exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  have ιd (j : ℤ) (x : G.X j) :
      ((resF K t).d j (j + 1)).hom ((ι.f j).hom x) = (ι.f (j + 1)).hom ((G.d j (j + 1)).hom x) := by
    have := hom_congr (ι.comm j (j + 1)) x
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
  let αG := ι ≫ resα ht
  have hαG (j : ℤ) (x : G.X j) : (αG.f j).hom x = ((resα ht).f j).hom ((ι.f j).hom x) := rfl
  have hfgj (j : ℤ) (hj : n ≤ j) (hjt : j < t) : (Wst K t (t - (j + 1)).toNat).FG :=
    ih _ (by omega)
  have hGt (j : ℤ) (hj : t < j) : IsZero (G.X j) := by
    by_cases hjn : j < n
    · exact zeroG j hjn
    · have := isoι j (by omega)
      exact (resF_zero K t j (by omega)).of_iso (asIso (ι.f j))
  have hGpf (j : ℤ) : Module.Projective B (G.X j) ∧ Module.Finite B (G.X j) := by
    by_cases hjn : j < n
    · have := ModuleCat.isZero_iff_subsingleton.mp (zeroG j hjn)
      exact ⟨inferInstance, inferInstance⟩
    · have := isoι j (by omega)
      have := stages_fin K t (t - j).toNat
      have h1 : Module.Finite B ((resF K t).X j) := this.1
      have h2 : Module.Projective B ((resF K t).X j) := this.2
      exact ⟨Module.Projective.of_equiv (asIso (ι.f j)).toLinearEquiv.symm,
        Module.Finite.equiv (asIso (ι.f j)).toLinearEquiv.symm⟩
  have : CochainComplex.IsStrictlyLE G t := (CochainComplex.isStrictlyLE_iff G t).2 hGt
  have : ∀ j, Projective (G.X j) := fun j => by
    have := (hGpf j).1
    exact ModuleCat.projective_of_categoryTheory_projective _
  have := CochainComplex.isKProjective_of_projective G t
  have hcone (j : ℤ) (hj : n ≤ j) : (mappingCone αG).ExactAt j := by
    refine cone_exact_of αG (i := j - 1) (j := j) (k := j + 1) (l := j + 1 + 1) (by omega) rfl rfl
      (fun x g hx hxg => ?_) (fun g hg => ?_)
    · obtain ⟨y, hy⟩ := injF ht j (fun h => hfgj j hj (by omega)) ((ι.f (j + 1)).hom x) g
        (by rw [ιd, hx, map_zero]) (by rw [← hαG]; exact hxg)
      obtain ⟨y', rfl⟩ := ιsurj j hj y
      refine ⟨y', ιinj (j + 1) (by omega) ?_⟩
      rw [← ιd, hy]
    · obtain ⟨x, hx, hxg⟩ := surjF ht j (hfgj j hj) g hg
      obtain ⟨x', rfl⟩ := ιsurj j hj x
      refine ⟨x', 0, ιinj (j + 1) (by omega) ?_, ?_⟩
      · rw [← ιd, hx, map_zero]
      · rw [map_zero, add_zero, hαG, hxg]
  have hWG := W_fg hK hKf n t zeroG hGt (fun j => (hGpf j).1) (fun j => (hGpf j).2) αG hcone
  have hWF : (Wgen ((resF K t).d n (n + 1)) ((resα ht).f n) (K.d (n - 1) n)).FG := by
    have : Wgen ((resF K t).d n (n + 1)) ((resα ht).f n) (K.d (n - 1) n) =
        (Wgen (G.d n (n + 1)) (αG.f n) (K.d (n - 1) n)).map
          (LinearMap.prodMap (ι.f n).hom LinearMap.id) := by
      ext ⟨z, y⟩
      rw [mem_Wgen, Submodule.mem_map]
      constructor
      · rintro ⟨hz, hy⟩
        obtain ⟨z', rfl⟩ := ιsurj n le_rfl z
        refine ⟨(z', y), (mem_Wgen _ _ _ _).2 ⟨ιinj (n + 1) (by omega) ?_, ?_⟩, rfl⟩
        · rw [← ιd, map_zero]
          exact hz
        · rw [hαG]
          exact hy
      · rintro ⟨⟨z', y'⟩, hp, hpe⟩
        rw [mem_Wgen] at hp
        simp only [LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk.injEq] at hpe
        obtain ⟨rfl, rfl⟩ := hpe
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [ιd, hp.1, map_zero]
        · rw [← hαG]
          exact hp.2
    rw [this]
    exact hWG.map _
  rw [resF_d] at hWF
  have hT := W_transfer (t - n).toNat (t - (n + 1)).toNat (n - 1) n (by omega) (by omega)
    (by omega) hWF
  rwa [show (t - n).toNat = m by omega] at hT

private lemma resolution_of (hK : IsPseudoCoherentComplex B K)
    (hKf : ∀ j, Module.Finite B (K.X j)) : Nonempty (PseudoCoherentResolution B K) := by
  have hc (j : ℤ) := coneF ht j (fun _ => all_fg ht hK hKf _)
  refine ⟨{ complex := resF K t
            upper := t
            above := fun j hj => resF_zero K t j (by omega)
            finite := fun j => (stages_fin K t _).1
            projective := fun j => (stages_fin K t _).2
            augmentation := resα ht
            quasiIso := ⟨fun j => ?_⟩ }⟩
  have h1 := ((cone_exactAt_iff (resα ht) (j - 1)).1 (hc (j - 1))).2
  rw [sub_add_cancel] at h1
  have h2 := ((cone_exactAt_iff (resα ht) j).1 (hc j)).1
  exact (quasiIsoAt_iff_isIso_homologyMap (resα ht) j).2 (isIso_of_mono_of_epi _)

end Construction

end Resolution

private lemma resolution_exists {A B : CommRingCat.{u}} {α : A ⟶ B}
    (P : RelativePerfectComplex α) : Nonempty (PseudoCoherentResolution B P.complex) :=
  resolution_of (t := P.upper + 1) (fun j hj => P.outside j (.inr (by omega)))
    P.pseudoCoherent (fun j => by have := P.finitePresentation j; infer_instance)

private lemma resolution_transfer {P : CochainComplex (ModuleCat.{u} B) ℤ}
    (r : PseudoCoherentResolution B P) (e : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj K) :
    ∃ r' : PseudoCoherentResolution B K, r'.complex = r.complex := by
  have : r.complex.IsStrictlyLE r.upper :=
    (r.complex.isStrictlyLE_iff _).2 fun i hi => r.above i hi
  have : ∀ n, Projective (r.complex.X n) := fun n => by
    have := r.projective n
    exact ModuleCat.projective_of_categoryTheory_projective _
  have := CochainComplex.isKProjective_of_projective r.complex r.upper
  have := r.quasiIso
  let q := HomotopyCategory.quotient (ModuleCat.{u} B) (ComplexShape.up ℤ)
  let c := DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)
  let a := DerivedCategory.Q.map r.augmentation ≫ e.hom
  obtain ⟨b, hb⟩ := (CochainComplex.IsKProjective.Qh_map_bijective r.complex (q.obj K)).2
    (c.hom.app r.complex ≫ a ≫ c.inv.app K)
  obtain ⟨β, rfl⟩ := q.map_surjective b
  have hβ : DerivedCategory.Q.map β = a := by
    have h := c.hom.naturality β
    rw [Functor.comp_map, hb, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id] at h
    exact ((cancel_epi _).1 h).symm
  have hq : QuasiIso β := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, hβ]
    infer_instance
  exact ⟨{ r with augmentation := β, quasiIso := hq }, rfl⟩

end Helpers

/-- Adapt the native pseudo-coherent/finite-Tor criterion to the exact bounded-flat affine
presentation. -/
public theorem native_relative_perfect_affine_criterion (A B : CommRingCat.{u}) (α : A ⟶ B)
    (hflat : RingHom.Flat α.hom) (K : CochainComplex (ModuleCat.{u} B) ℤ) :
  IsCanonicalRelativePerfect α hflat K ↔ HasRelativePerfectPresentation α K
    := by
  constructor
  · exact affine_truncation α hflat
  · rintro ⟨P, ⟨e⟩⟩
    obtain ⟨r, l, u, h⟩ := canonical_of_resolution α hflat P (resolution_exists P).some
    obtain ⟨r', hr'⟩ := resolution_transfer r e
    refine ⟨r', l, u, fun M i hi => ?_⟩
    have hc : restrictedTensorComplex α r' M = restrictedTensorComplex α r M := by
      unfold restrictedTensorComplex
      rw [hr']
    rw [hc]
    exact h M i hi

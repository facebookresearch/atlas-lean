/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.DerivedAdjunction
public import MathlibExt.AlgebraicGeometry.DeligneCubicalModels.Internal.ShiftCompatibility
import MathlibExt.AlgebraicGeometry.AdelicCompletionOperationsAllPlaceIso
import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.LocalPull
import MathlibExt.AlgebraicGeometry.MarkedEvaluationTangentChainRule
import MathlibExt.AlgebraicGeometry.SymbolKoszulSheaves
import MathlibExt.AlgebraicGeometry.SymbolKoszulTails

/-!
# Koszul filtrations over two open subsets of the base

Let `f : X ⟶ Y` be a morphism of schemes, let `U` and `V` be open subsets of `Y`, and take module
sheaves with global sections on `X`. Assume given the comparisons of their subset tensors with those
of the restrictions to `f⁻¹(U)` and `f⁻¹(V)` (`OpenSubsetPullback`), and filtered Koszul sources of
the restricted sections at affine points of `U` and `V` (`FilteredKoszulSource`). Every step of the
Koszul filtration over `V` maps to the restriction to `f⁻¹(V)` of the direct image on `X` of the
same step over `U` (`tailMap`), compatibly with the inclusions (`tailMap_inclusion`) and with the
graded quotients (`tailMap_quotient`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Opposite
open HomologicalComplex
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.DeligneCubicalModels.Internal

open OpenDeligneSymbolSources DeligneSymbolModels FiniteCoverLocalComparison
open RelativeDeterminantPairings GenericSectionMaps CanonicalKoszulDeterminants
open DerivedAdjunction FourierMukai
open MarkedHomEvaluationDifferentials (pb_eq)
open _root_.AlgebraicGeometry.LineSectionBaseChange (pull_res)
open ModuleTensorPullbackSections (localPullback localPullbackOn)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-! ### Sections of pullbacks and of tensor products -/

section Sections

-- Morphisms from a subset tensor agree if they agree on pure tensors.
private theorem subsetTensor_hom_ext {Z : Scheme.{0}} {m : ℕ} {N : Fin m → Z.Modules}
    (t : Finset (Fin m)) {M : Z.Modules} {f g : subsetTensor N t ⟶ M}
    (h : ∀ (U : Z.Opens) (e : ∀ i, Γ(N i, U)),
      f.app U (subsetSection N U e t) = g.app U (subsetSection N U e t)) : f = g := by
  obtain ⟨P, u, hu, he⟩ := sectionTensor_generates N (t.sort (· ≤ ·)) (Finset.sort_nodup _ _)
  apply SheafOfModules.hom_ext
  apply ((PresheafOfModules.W_inverseImage_toPresheaf_iff Z.ringCatSheaf u).mp hu
    M.val M.isSheaf).injective
  ext U : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact he U.unop (ModuleCat.of Γ(Z, U.unop) Γ(M, U.unop)) (f.val.app U).hom (g.val.app U).hom
    (fun a ↦ h U.unop a) x

variable {Z X : Scheme.{0}} (g : Z ⟶ X) (M : X.Modules)

private theorem localPullbackSection_self (U : X.Opens) (a : Γ(M, U)) :
    localPullbackSection g M U (g ⁻¹ᵁ U) le_rfl a = localPullback g M U a := by
  rw [pb_eq]
  exact ConcreteCategory.congr_hom
    (((Scheme.Modules.pullback g).obj M).presheaf.map_id (op (g ⁻¹ᵁ U))) _

-- Along an open immersion, every section of the pullback is the pullback of a section.
private theorem exists_localPullbackSection [IsOpenImmersion g] (W : Z.Opens)
    (e : Γ((Scheme.Modules.pullback g).obj M, W)) :
    ∃ e' : Γ(M, g ''ᵁ W), localPullbackSection g M (g ''ᵁ W) W
      (g.preimage_image_eq W).ge e' = e := by
  let κ := (Scheme.Modules.restrictFunctorIsoPullback g).app M
  let e' : Γ(M, g ''ᵁ W) := κ.inv.app W e
  refine ⟨e', ?_⟩
  have hκ : κ.hom.app W (κ.inv.app W e) = e :=
    congrArg (fun u ↦ Scheme.Modules.Hom.app u W e) κ.inv_hom_id
  have hu : κ.hom.app (g ⁻¹ᵁ (g ''ᵁ W))
      (M.presheaf.map (homOfLE (g.image_preimage_le (g ''ᵁ W))).op e') =
      localPullback g M (g ''ᵁ W) e' :=
    congrArg (fun u ↦ Scheme.Modules.Hom.app u (g ''ᵁ W) e')
      (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction g)
        (Scheme.Modules.pullbackPushforwardAdjunction g) M)
  rw [pb_eq, localPullbackOn, ← hu]
  have hn := PresheafOfModules.naturality_apply κ.hom.val
    (homOfLE (g.preimage_image_eq W).ge).op
    (M.presheaf.map (homOfLE (g.image_preimage_le (g ''ᵁ W))).op e')
  refine Eq.trans hn.symm (Eq.trans ?_ hκ)
  refine congrArg (κ.hom.app W) ?_
  change M.presheaf.map (g.opensFunctor.map (homOfLE (g.preimage_image_eq W).ge)).op
    (M.presheaf.map (homOfLE (g.image_preimage_le (g ''ᵁ W))).op e') = e'
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun φ ↦ φ e') (M.presheaf.map_id (op (g ''ᵁ W)))

end Sections

/-! ### The Koszul complexes -/

private theorem map_ι_mapBiproduct {C D ι : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (M : ι → C)
    [HasBiproduct M] [PreservesBiproduct M F] (i : ι) :
    F.map (biproduct.ι M i) ≫ (F.mapBiproduct M).hom = biproduct.ι (F.obj ∘ M) i := by
  rw [← Iso.eq_comp_inv, Functor.mapBiproduct_inv, biproduct.ι_desc]

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {m : ℕ} {L : Fin m → X.Modules} {U V : Y.Opens}

section Koszul

variable [HasDerivedPullbacks.{0}] (A : OpenSubsetPullback f L V) (B : OpenSubsetPullback f L U)

-- The comparison of the two restrictions of a subset tensor.
private def summandMap (t : Finset (Fin m)) :
    subsetTensor (openLines f L V) t ⟶
      (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).obj
        (subsetTensor (openLines f L U) t)) :=
  (A.subset t).inv ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
    ((Scheme.Modules.pullbackPushforwardAdjunction (f ⁻¹ᵁ U).ι).homEquiv _ _ (B.subset t).hom)

-- The comparison sends the pure tensor of restricted sections to that of restricted sections.
private theorem summandMap_pure (t : Finset (Fin m)) {W₁ : X.Opens}
    {W : (f ⁻¹ᵁ V).toScheme.Opens} (h : W ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ W₁) (e : ∀ i, Γ(L i, W₁)) :
    (summandMap A B t).app W (subsetSection (openLines f L V) W
      (fun i ↦ localPullbackSection (f ⁻¹ᵁ V).ι (L i) W₁ W h (e i)) t) =
    localPullbackSection (f ⁻¹ᵁ V).ι ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).obj
      (subsetTensor (openLines f L U) t)) W₁ W h
        (subsetSection (openLines f L U) ((f ⁻¹ᵁ U).ι ⁻¹ᵁ W₁)
          (fun i ↦ localPullbackSection (f ⁻¹ᵁ U).ι (L i) W₁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ W₁) le_rfl
            (e i)) t) := by
  have h₁ : (A.subset t).inv.app W ((A.subset t).hom.app W
      (localPullbackSection (f ⁻¹ᵁ V).ι (subsetTensor L t) W₁ W h (subsetSection L W₁ e t))) = _ :=
    congrArg (fun u ↦ Scheme.Modules.Hom.app u W
      (localPullbackSection (f ⁻¹ᵁ V).ι (subsetTensor L t) W₁ W h (subsetSection L W₁ e t)))
      (A.subset t).hom_inv_id
  rw [A.normalized] at h₁
  rw [summandMap, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, h₁]
  refine (localPullbackSection_map (f ⁻¹ᵁ V).ι _ W₁ W h _).trans ?_
  refine congrArg (localPullbackSection (f ⁻¹ᵁ V).ι _ W₁ W h) ?_
  rw [Adjunction.homEquiv_unit]
  refine Eq.trans ?_ (B.normalized t W₁ _ le_rfl e)
  rw [localPullbackSection_self]
  rfl

variable {σ : ∀ i, Γ(L i, ⊤)} {a : ∀ i, Γ(openLines f L V i, ⊤)}
  {b : ∀ i, Γ(openLines f L U i, ⊤)}
  (ha : ∀ i, a i = localPullbackSection (f ⁻¹ᵁ V).ι (L i) ⊤ ⊤ le_rfl (σ i))
  (hb : ∀ i, b i = localPullbackSection (f ⁻¹ᵁ U).ι (L i) ⊤ ⊤ le_rfl (σ i))
  (K : FullSectionKoszul (openLines f L V) a) (K' : FullSectionKoszul (openLines f L U) b)

include ha hb in
private theorem insertion_summandMap (t : Finset (Fin m)) (j : Fin m) (hj : j ∉ t) :
    K.insertion t j hj ≫ summandMap A B (insert j t) =
      summandMap A B t ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
        ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map (K'.insertion t j hj)) := by
  apply subsetTensor_hom_ext
  intro W e
  choose e' he' using fun i ↦ exists_localPullbackSection (f ⁻¹ᵁ V).ι (L i) W (e i)
  let W₁ := (f ⁻¹ᵁ V).ι ''ᵁ W
  have h : W ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ W₁ := ((f ⁻¹ᵁ V).ι.preimage_image_eq W).ge
  have hV : (fun i ↦ if i = j then (openLines f L V i).val.map
      (homOfLE (le_top : W ≤ ⊤)).op (a i) else e i) = fun i ↦
        localPullbackSection (f ⁻¹ᵁ V).ι (L i) W₁ W h (if i = j then
          (L i).presheaf.map (homOfLE (le_top : W₁ ≤ ⊤)).op (σ i) else e' i) := by
    funext i
    split_ifs with hi
    · rw [ha, pb_eq, pb_eq]
      exact pull_res _ _ _ _ _ _ _
    · exact (he' i).symm
  have hU : (fun i ↦ if i = j then (openLines f L U i).val.map
      (homOfLE (le_top : (f ⁻¹ᵁ U).ι ⁻¹ᵁ W₁ ≤ ⊤)).op (b i) else
        localPullbackSection (f ⁻¹ᵁ U).ι (L i) W₁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ W₁) le_rfl (e' i)) = fun i ↦
        localPullbackSection (f ⁻¹ᵁ U).ι (L i) W₁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ W₁) le_rfl (if i = j then
          (L i).presheaf.map (homOfLE (le_top : W₁ ≤ ⊤)).op (σ i) else e' i) := by
    funext i
    split_ifs with hi
    · rw [hb, pb_eq, pb_eq]
      exact pull_res _ _ _ _ _ _ _
    · rfl
  have he : e = fun i ↦ localPullbackSection (f ⁻¹ᵁ V).ι (L i) W₁ W h (e' i) :=
    funext fun i ↦ (he' i).symm
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, K.insertion_normalized, hV,
    summandMap_pure, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  nth_rewrite 1 [he]
  rw [summandMap_pure]
  refine Eq.trans ?_ (localPullbackSection_map (f ⁻¹ᵁ V).ι _ W₁ W h _).symm
  refine congrArg (localPullbackSection (f ⁻¹ᵁ V).ι _ W₁ W h) ?_
  rw [← hU]
  exact (K'.insertion_normalized t j hj _ _).symm

include ha hb in
private theorem block_summandMap (t u : Finset (Fin m)) :
    K.block t u ≫ summandMap A B u = summandMap A B t ≫
      (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
        ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map (K'.block t u)) := by
  by_cases h : ∃ j, j ∉ t ∧ insert j t = u
  · obtain ⟨j, hj, rfl⟩ := h
    rw [K.differential_insert t j hj, K'.differential_insert t j hj, Functor.map_zsmul,
      Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      insertion_summandMap A B ha hb K K' t j hj]
  · push Not at h
    rw [K.differential_other t u h, K'.differential_other t u h, zero_comp, Functor.map_zero,
      Functor.map_zero, comp_zero]

-- The sum of the subset tensors of degree `p` on `X`.
abbrev sumTensor (L : Fin m → X.Modules) (p : ℤ) : X.Modules :=
  biproduct (fun t : GradedSubsets m p ↦ subsetTensor L t.val)

-- Its restriction is the term of degree `p` of the Koszul complex over the open subset.
def sideTerm (K : KoszulSubsetTerms (openLines f L V)) (p : ℤ) :
    (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj (sumTensor L p) ≅ K.cochain.X p :=
  (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).mapBiproduct _ ≪≫
    biproduct.mapIso (fun t ↦ A.subset t.val) ≪≫ (K.terms p).symm

theorem ι_sideTerm (K : KoszulSubsetTerms (openLines f L V)) (t : Finset (Fin m)) :
    (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map (biproduct.ι
      (fun u : GradedSubsets m (subsetDegree t) ↦ subsetTensor L u.val) ⟨t, rfl⟩) ≫
        (sideTerm A K (subsetDegree t)).hom = (A.subset t).hom ≫ K.inclusion t := by
  have h := map_ι_mapBiproduct (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι)
    (fun u : GradedSubsets m (subsetDegree t) ↦ subsetTensor L u.val) ⟨t, rfl⟩
  rw [sideTerm, Iso.trans_hom, Iso.trans_hom, ← assoc]
  refine (congrArg (· ≫ _) h).trans ?_
  rw [biproduct.mapIso_hom, ← assoc]
  refine (congrArg (· ≫ _) (biproduct.ι_map (fun u : GradedSubsets m (subsetDegree t) ↦
    (A.subset u.val).hom) ⟨t, rfl⟩)).trans (assoc _ _ _)

section Terms

variable (K : KoszulSubsetTerms (openLines f L V)) (K' : KoszulSubsetTerms (openLines f L U))

-- The comparison of the two Koszul complexes in degree `p`.
private def termMap (p : ℤ) : K.cochain.X p ⟶
    (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj
      ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).obj (K'.cochain.X p)) :=
  (sideTerm A K p).inv ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
    ((Scheme.Modules.pullbackPushforwardAdjunction (f ⁻¹ᵁ U).ι).homEquiv _ _
      (sideTerm B K' p).hom)

private theorem inclusion_termMap (t : Finset (Fin m)) :
    K.inclusion t ≫ termMap A B K K' (subsetDegree t) = summandMap A B t ≫
      (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
        ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map (K'.inclusion t)) := by
  have h : K.inclusion t ≫ (sideTerm A K (subsetDegree t)).inv = (A.subset t).inv ≫
      (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map (biproduct.ι
        (fun u : GradedSubsets m (subsetDegree t) ↦ subsetTensor L u.val) ⟨t, rfl⟩) := by
    rw [Iso.comp_inv_eq, assoc, ι_sideTerm, Iso.inv_hom_id_assoc]
  rw [termMap, ← assoc, h, assoc, summandMap, assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← Adjunction.homEquiv_naturality_left, ι_sideTerm, Adjunction.homEquiv_naturality_right]

private theorem termMap_π {p : ℤ} (t : GradedSubsets m p) :
    termMap A B K K' p ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
      ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map ((K'.terms p).hom ≫ biproduct.π _ t)) =
        (K.terms p).hom ≫ biproduct.π _ t ≫ summandMap A B t.val := by
  rw [← cancel_epi (K.terms p).inv, Iso.inv_hom_id_assoc]
  apply biproduct.hom_ext'
  rintro ⟨u, rfl⟩
  have h := inclusion_termMap A B K K' u
  rw [KoszulSubsetTerms.inclusion, assoc] at h
  rw [reassoc_of% h, ← Functor.map_comp, ← Functor.map_comp, KoszulSubsetTerms.inclusion, assoc,
    Iso.inv_hom_id_assoc]
  by_cases ht : (⟨u, rfl⟩ : GradedSubsets m (subsetDegree u)) = t
  · subst ht
    simp
  · rw [biproduct.ι_π_ne _ ht, biproduct.ι_π_ne_assoc _ ht]
    simp

private theorem termMap_projection (t : Finset (Fin m)) :
    termMap A B K K' (subsetDegree t) ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
      ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map (K'.projection t)) =
        K.projection t ≫ summandMap A B t :=
  (termMap_π A B K K' ⟨t, rfl⟩).trans (assoc _ _ _).symm

end Terms

omit [HasDerivedPullbacks.{0}] in
-- Maps into the comparison target agree if they agree after projection to the subset tensors.
private theorem ext_projection (K' : KoszulSubsetTerms (openLines f L U))
    {W : (f ⁻¹ᵁ V).toScheme.Modules} {p : ℤ}
    {g h : W ⟶ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj
      ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).obj (K'.cochain.X p))}
    (e : ∀ t : GradedSubsets m p, g ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
      ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map ((K'.terms p).hom ≫ biproduct.π _ t)) =
        h ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
          ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map ((K'.terms p).hom ≫ biproduct.π _ t))) :
    g = h := by
  let E := Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pullback (f ⁻¹ᵁ V).ι
  have t : 𝟙 (E.obj (K'.cochain.X p)) = ∑ t : GradedSubsets m p,
      E.map ((K'.terms p).hom ≫ biproduct.π _ t) ≫ E.map (biproduct.ι
        (fun t : GradedSubsets m p ↦ subsetTensor (openLines f L U) t.val) t ≫
          (K'.terms p).inv) := by
    have h := congrArg (fun k ↦ E.map ((K'.terms p).hom ≫ k ≫ (K'.terms p).inv))
      (biproduct.total (f := fun t : GradedSubsets m p ↦ subsetTensor (openLines f L U) t.val))
    simp only [id_comp, Iso.hom_inv_id] at h
    rw [← E.map_id, ← h, Preadditive.sum_comp, Preadditive.comp_sum, Functor.map_sum]
    simp only [assoc, ← Functor.map_comp]
  change W ⟶ E.obj (K'.cochain.X p) at g h
  rw [← comp_id g, ← comp_id h, t, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← assoc, ← assoc]
  exact congrArg (· ≫ _) (e u)

-- The comparison of the two Koszul complexes.
private def koszulMap :
    K.cochain ⟶ (pullC (f ⁻¹ᵁ V).ι).obj ((pushC (f ⁻¹ᵁ U).ι).obj K'.cochain) where
  f := termMap A B K.toKoszulSubsetTerms K'.toKoszulSubsetTerms
  comm' i j _ := by
    rw [← cancel_epi (K.terms i).inv]
    apply biproduct.hom_ext'
    rintro ⟨t, rfl⟩
    apply ext_projection
    rintro ⟨u, rfl⟩
    have h₁ := block_summandMap A B ha hb K K' t u
    unfold KoszulSubsetTerms.block at h₁
    simp only [Functor.map_comp, assoc] at h₁
    have h₂ := inclusion_termMap A B K.toKoszulSubsetTerms K'.toKoszulSubsetTerms t
    have h₃ := termMap_projection A B K.toKoszulSubsetTerms K'.toKoszulSubsetTerms u
    have h₄ : (K.inclusion t ≫ termMap A B K.toKoszulSubsetTerms K'.toKoszulSubsetTerms
        (subsetDegree t)) ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
          ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map
            (K'.cochain.d (subsetDegree t) (subsetDegree u))) ≫
          (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
            ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map (K'.projection u)) =
        K.inclusion t ≫ K.cochain.d (subsetDegree t) (subsetDegree u) ≫
          termMap A B K.toKoszulSubsetTerms K'.toKoszulSubsetTerms (subsetDegree u) ≫
          (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
            ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map (K'.projection u)) := by
      rw [h₂, h₃, assoc, h₁]
    simp only [KoszulSubsetTerms.inclusion, assoc] at h₄ ⊢
    exact h₄

end Koszul

/-! ### The graded quotients -/

section Graded

-- The adjunction of pullback and direct image along the preimage of `U`, on complexes.
abbrev openAdj (f : X ⟶ Y) (U : Y.Opens) : pullC (f ⁻¹ᵁ U).ι ⊣ pushC (f ⁻¹ᵁ U).ι :=
  adjC (Scheme.Modules.pullbackPushforwardAdjunction (f ⁻¹ᵁ U).ι)

variable [HasDerivedPullbacks.{0}]

-- The term of degree `p` of the Koszul complex over `U`, as a complex in degree `p`.
def singleTerm (B : OpenSubsetPullback f L U) (K : KoszulSubsetTerms (openLines f L U)) (p : ℤ) :
    (pullC (f ⁻¹ᵁ U).ι).obj ((CochainComplex.singleFunctor X.Modules p).obj (sumTensor L p)) ≅
      (CochainComplex.singleFunctor (f ⁻¹ᵁ U).toScheme.Modules p).obj (K.cochain.X p) :=
  (singleMapHomologicalComplex (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι) (.up ℤ) p).app _ ≪≫
    (single _ (.up ℤ) p).mapIso (sideTerm B K p)

theorem singleTerm_hom_f (B : OpenSubsetPullback f L U) (K : KoszulSubsetTerms (openLines f L U))
    (p : ℤ) : (singleTerm B K p).hom.f p =
      (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map (singleObjXSelf (.up ℤ) p (sumTensor L p)).hom ≫
        (sideTerm B K p).hom ≫ (singleObjXSelf (.up ℤ) p (K.cochain.X p)).inv := by
  have h₁ := singleMapHomologicalComplex_hom_app_self
    (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι) (.up ℤ) p (sumTensor L p)
  have h₂ := single_map_f_self (c := .up ℤ) p (sideTerm B K p).hom
  rw [singleTerm, Iso.trans_hom, comp_f]
  refine (congrArg₂ (· ≫ ·) h₁ h₂).trans ?_
  rw [assoc, Iso.inv_hom_id_assoc]

variable (A : OpenSubsetPullback f L V) (B : OpenSubsetPullback f L U)
  (K : KoszulSubsetTerms (openLines f L V)) (K' : KoszulSubsetTerms (openLines f L U)) (p : ℤ)

-- The comparison of the graded quotients of degree `p`.
def gradedMap :
    (CochainComplex.singleFunctor (f ⁻¹ᵁ V).toScheme.Modules p).obj (K.cochain.X p) ⟶
      (pullC (f ⁻¹ᵁ V).ι).obj ((pushC (f ⁻¹ᵁ U).ι).obj
        ((CochainComplex.singleFunctor (f ⁻¹ᵁ U).toScheme.Modules p).obj (K'.cochain.X p))) :=
  (singleTerm A K p).inv ≫ (pullC (f ⁻¹ᵁ V).ι).map
    ((openAdj f U).homEquiv _ _ (singleTerm B K' p).hom)

private theorem gradedMap_f :
    (singleObjXSelf (.up ℤ) p (K.cochain.X p)).inv ≫ (gradedMap A B K K' p).f p =
      termMap A B K K' p ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
        ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map
          (singleObjXSelf (.up ℤ) p (K'.cochain.X p)).inv) := by
  have h₁ : (singleObjXSelf (.up ℤ) p (K.cochain.X p)).inv ≫ (singleTerm A K p).inv.f p =
      (sideTerm A K p).inv ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
        (singleObjXSelf (.up ℤ) p (sumTensor L p)).inv := by
    have h := singleTerm_hom_f A K p
    have e : (singleTerm A K p).hom.f p ≫ (singleTerm A K p).inv.f p = 𝟙 _ := by
      rw [← comp_f, Iso.hom_inv_id, id_f]
    rw [Iso.inv_comp_eq, ← cancel_epi ((singleTerm A K p).hom.f p), e, h]
    simp only [assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    rfl
  have h₂ : ((openAdj f U).homEquiv _ _ (singleTerm B K' p).hom).f p =
      (singleObjXSelf (.up ℤ) p (sumTensor L p)).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (f ⁻¹ᵁ U).ι).homEquiv _ _
          (sideTerm B K' p).hom ≫ (Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map
            (singleObjXSelf (.up ℤ) p (K'.cochain.X p)).inv := by
    rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left,
      ← singleTerm_hom_f, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    rfl
  rw [gradedMap, comp_f]
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (assoc _ _ _).trans ?_
  rw [termMap, assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
  refine congrArg (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map ?_
  refine (congrArg (_ ≫ ·) h₂).trans ?_
  rw [Iso.inv_hom_id_assoc]

end Graded

/-! ### The steps of the filtration -/

section Lifts

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {W A B : CochainComplex C ℤ}

-- A map from a complex in degrees at least `p` lifts along a map which is an isomorphism there.
private theorem exists_lift (i : A ⟶ B) (g : W ⟶ B) (p : ℤ) (hi : ∀ n, p ≤ n → IsIso (i.f n))
    (hW : ∀ n, n < p → IsZero (W.X n)) : ∃ l : W ⟶ A, l ≫ i = g := by
  classical
  let c (n : ℤ) : W.X n ⟶ A.X n :=
    if h : p ≤ n then have := hi n h; g.f n ≫ inv (i.f n) else 0
  have hc (n : ℤ) : c n ≫ i.f n = g.f n := by
    by_cases h : p ≤ n
    · simp [c, h]
    · exact (hW n (lt_of_not_ge h)).eq_of_src _ _
  refine ⟨⟨c, ?_⟩, by ext n : 1; exact hc n⟩
  intro n k hk
  by_cases h : p ≤ n
  · have hk' : n + 1 = k := hk
    have := hi k (by omega)
    rw [← cancel_mono (i.f k), assoc, assoc, ← i.comm, ← assoc, hc, hc, g.comm]
  · exact (hW n (lt_of_not_ge h)).eq_of_src _ _

-- Such a lift is unique.
private theorem lift_unique {i : A ⟶ B} {l l' : W ⟶ A} (p : ℤ)
    (hi : ∀ n, p ≤ n → IsIso (i.f n)) (hW : ∀ n, n < p → IsZero (W.X n))
    (h : l ≫ i = l' ≫ i) : l = l' := by
  ext n : 1
  by_cases hn : p ≤ n
  · have := hi n hn
    exact (cancel_mono (i.f n)).1 (congrArg (fun k ↦ k.f n) h)
  · exact (hW n (lt_of_not_ge hn)).eq_of_src _ _

end Lifts

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]

section Steps

variable {a : ∀ i, Γ(openLines f L V i, ⊤)} {b : ∀ i, Γ(openLines f L U i, ⊤)}
  {K : FullSectionKoszul (openLines f L V) a} {K' : FullSectionKoszul (openLines f L U) b}
  {R : CommRingCat.{0}} {q : Spec R ⟶ V.toScheme} {r : Spec R ⟶ U.toScheme}
  {P : Presentations (restrictedMap f V) (openLines f L V) R q}
  {Q : Presentations (restrictedMap f U) (openLines f L U) R r}
  {M : TotalTermModel R (fun t ↦ (P t).complex)} {M' : TotalTermModel R (fun t ↦ (Q t).complex)}

-- The comparison target for step `p` agrees with that of the full complex in degrees at least `p`.
private theorem isIso_transfer_sheafInFull
    (S : FilteredKoszulSource (restrictedMap f U) (openLines f L U) b K' R r Q M') (p n : ℤ)
    (hn : p ≤ n) :
    IsIso (((pullC (f ⁻¹ᵁ V).ι).map ((pushC (f ⁻¹ᵁ U).ι).map (S.sheafInFull p))).f n) := by
  have : IsIso ((S.sheafInFull p).f n) := by
    rw [S.retained p n hn]
    infer_instance
  exact inferInstanceAs (IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
    ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map ((S.sheafInFull p).f n))))

variable (A : OpenSubsetPullback f L V) (B : OpenSubsetPullback f L U) {σ : ∀ i, Γ(L i, ⊤)}
  (ha : ∀ i, a i = localPullbackSection (f ⁻¹ᵁ V).ι (L i) ⊤ ⊤ le_rfl (σ i))
  (hb : ∀ i, b i = localPullbackSection (f ⁻¹ᵁ U).ι (L i) ⊤ ⊤ le_rfl (σ i))
  (T : FilteredKoszulSource (restrictedMap f V) (openLines f L V) a K R q P M)
  (S : FilteredKoszulSource (restrictedMap f U) (openLines f L U) b K' R r Q M') (p : ℤ)

private theorem exists_tailMap : ∃ l : T.sheaf p ⟶
    (pullC (f ⁻¹ᵁ V).ι).obj ((pushC (f ⁻¹ᵁ U).ι).obj (S.sheaf p)),
    l ≫ (pullC (f ⁻¹ᵁ V).ι).map ((pushC (f ⁻¹ᵁ U).ι).map (S.sheafInFull p)) =
      T.sheafInFull p ≫ koszulMap A B ha hb K K' :=
  exists_lift _ _ p (isIso_transfer_sheafInFull S p) (T.sheafZero p)

-- The comparison of the steps `p` of the two filtrations.
@[no_expose] def tailMap :
    T.sheaf p ⟶ (pullC (f ⁻¹ᵁ V).ι).obj ((pushC (f ⁻¹ᵁ U).ι).obj (S.sheaf p)) :=
  (exists_tailMap A B ha hb T S p).choose

private theorem tailMap_inFull :
    tailMap A B ha hb T S p ≫ (pullC (f ⁻¹ᵁ V).ι).map ((pushC (f ⁻¹ᵁ U).ι).map (S.sheafInFull p)) =
      T.sheafInFull p ≫ koszulMap A B ha hb K K' :=
  (exists_tailMap A B ha hb T S p).choose_spec

theorem tailMap_inclusion :
    tailMap A B ha hb T S (p + 1) ≫ (pullC (f ⁻¹ᵁ V).ι).map
      ((pushC (f ⁻¹ᵁ U).ι).map (S.sheafInclusion p)) =
        T.sheafInclusion p ≫ tailMap A B ha hb T S p := by
  refine lift_unique p (isIso_transfer_sheafInFull S p)
    (fun n hn ↦ T.sheafZero (p + 1) n (by omega)) ?_
  rw [assoc, assoc, tailMap_inFull, ← Functor.map_comp, ← Functor.map_comp,
    S.sheafInclusion_normalized, tailMap_inFull, ← assoc, T.sheafInclusion_normalized]

theorem tailMap_quotient :
    tailMap A B ha hb T S p ≫ (pullC (f ⁻¹ᵁ V).ι).map
      ((pushC (f ⁻¹ᵁ U).ι).map (S.sheafQuotient p)) = T.sheafQuotient p ≫
        gradedMap A B K.toKoszulSubsetTerms K'.toKoszulSubsetTerms p := by
  ext n : 1
  by_cases hn : n = p
  · subst hn
    have h₁ := congrArg (fun k ↦ k.f n) (tailMap_inFull A B ha hb T S n)
    have h₂ := gradedMap_f A B K.toKoszulSubsetTerms K'.toKoszulSubsetTerms n
    have h₃ : ((pullC (f ⁻¹ᵁ V).ι).map ((pushC (f ⁻¹ᵁ U).ι).map (S.sheafQuotient n))).f n =
        ((pullC (f ⁻¹ᵁ V).ι).map ((pushC (f ⁻¹ᵁ U).ι).map (S.sheafInFull n))).f n ≫
          (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map
            (singleObjXSelf (.up ℤ) n (K'.cochain.X n)).inv) := by
      change (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map ((Scheme.Modules.pushforward
        (f ⁻¹ᵁ U).ι).map ((S.sheafQuotient n).f n)) = _
      rw [S.quotient_f, Functor.map_comp, Functor.map_comp]
      rfl
    rw [comp_f, comp_f] at h₁ ⊢
    rw [T.quotient_f, assoc, h₂, h₃, ← assoc, h₁, assoc]
    rfl
  · have hz : IsZero (((pullC (f ⁻¹ᵁ V).ι).obj ((pushC (f ⁻¹ᵁ U).ι).obj
        ((CochainComplex.singleFunctor (f ⁻¹ᵁ U).toScheme.Modules p).obj
          (K'.cochain.X p)))).X n) :=
      (Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map_isZero
        (isZero_single_obj_X (.up ℤ) p _ n hn)
    exact hz.eq_of_tgt _ _

end Steps

end MathlibExt.AlgebraicGeometry.DeligneCubicalModels.Internal

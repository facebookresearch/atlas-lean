/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleEquivalence
import MathlibExt.AlgebraicGeometry.SmallEtaleStructureSheaf
import MathlibExt.AlgebraicGeometry.SmallEtaleSubcanonical
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Group.Shrink
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Sites.PreservesLimits

/-!
# The native small étale site of an algebraic space

The chart site admits sheafification of abelian groups in the scheme universe. Its local
bijections are exactly the maps inverted by sheafification, and its structure presheaf is a
sheaf of rings.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

universe u

noncomputable section

section Sheafification

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)

-- The tests depend on the target. The category itself need not be essentially small.
private def SmallCoverTests : Prop :=
  ∀ U : C, ∃ (I : Type u) (V : I → C) (f : ∀ i, V i ⟶ U),
    ∀ S T : Sieve U, S ∈ J U → (∀ i, S (f i) → T (f i)) → T ∈ J U

private lemma small_sections (tests : SmallCoverTests J) (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (U : C) : Small.{u} ((sheafify J (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1})).obj (op U)) := by
  obtain ⟨I, V, f, test⟩ := tests U
  let η := toSheafify J (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1})
  let Q := (presheafToSheaf J _).obj (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1})
  let code : Q.obj.obj (op U) → ∀ i, Set (P.obj (op (V i))) := fun s i ↦
    {x | η.app (op (V i)) (ULift.up x) = Q.obj.map (f i).op s}
  apply small_of_injective (f := code)
  intro s t h
  have hS : Presheaf.equalizerSieve s t ∈ J U := by
    apply test _ _ (Presheaf.imageSieve_mem J η s)
    rintro i ⟨⟨x⟩, hx⟩
    have ht : x ∈ code t i := h ▸ (show x ∈ code s i from hx)
    exact hx.symm.trans ht
  exact Q.isSeparated U _ hS _ _ fun _ _ hf ↦ hf

private lemma small_sheaf_lift (Q : Sheaf J AddCommGrpCat.{u + 1})
    (h : ∀ U, Small.{u} (Q.obj.obj U)) :
    (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}).essImage Q := by
  let F := AddCommGrpCat.uliftFunctor.{u + 1, u}
  have hQ : ∀ U, F.essImage (Q.obj.obj U) := by
    intro U
    have := h U
    refine ⟨AddCommGrpCat.of (Shrink.{u} (Q.obj.obj U)), ⟨?_⟩⟩
    exact AddEquiv.toAddCommGrpIso (AddEquiv.ulift.trans Shrink.addEquiv)
  let Q' := Functor.essImage.liftFunctor Q.obj F hQ
  let e : Q' ⋙ F ≅ Q.obj := Functor.essImage.liftFunctorCompIso Q.obj F hQ
  have hQ' : Presheaf.IsSheaf J Q' := Presheaf.isSheaf_of_isSheaf_comp J Q' F
    ((Presheaf.isSheaf_of_iso_iff e).mpr Q.property)
  exact ⟨⟨Q', hQ'⟩, ⟨(fullyFaithfulSheafToPresheaf J _).preimageIso e⟩⟩

private lemma locallyBijective_ulift {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q) :
    J.W (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{u + 1}) ↔
      Presheaf.IsLocallyInjective J f ∧ Presheaf.IsLocallySurjective J f := by
  let g := Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{u + 1}
  have hinj (U : Cᵒᵖ) (x y : P.obj U) :
      Presheaf.equalizerSieve (F := P ⋙ AddCommGrpCat.uliftFunctor.{u + 1}) (X := U)
        (ULift.up x) (ULift.up y) = Presheaf.equalizerSieve (F := P) (X := U) x y := by
    ext V a
    exact ULift.up_injective.eq_iff
  have hsur (U : C) (s : Q.obj (op U)) :
      Presheaf.imageSieve g (U := U) (ULift.up s) = Presheaf.imageSieve f s := by
    ext V a
    exact ⟨fun ⟨⟨x⟩, hx⟩ ↦ ⟨x, ULift.up_injective hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨ULift.up x, congrArg ULift.up hx⟩⟩
  rw [J.W_iff_isLocallyBijective]
  constructor
  · rintro ⟨hi, hs⟩
    exact ⟨⟨fun {U} x y h ↦ by
      rw [← hinj U x y]
      exact hi.equalizerSieve_mem _ _ (congrArg ULift.up h)⟩,
      ⟨fun {U} s ↦ by rw [← hsur U s]; exact hs.imageSieve_mem _⟩⟩
  · rintro ⟨hi, hs⟩
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · rintro U ⟨x⟩ ⟨y⟩ h
      rw [hinj U x y]
      exact hi.equalizerSieve_mem _ _ (ULift.up_injective h)
    · rintro U ⟨s⟩
      rw [hsur U s]
      exact hs.imageSieve_mem _

private lemma small_sheafification (tests : SmallCoverTests J) :
    HasSheafify J AddCommGrpCat.{u} ∧ J.WEqualsLocallyBijective AddCommGrpCat.{u} := by
  let F := AddCommGrpCat.uliftFunctor.{u + 1, u}
  let i := (Functor.whiskeringRight Cᵒᵖ _ _).obj F
  let j := sheafCompose J F
  let L := i ⋙ presheafToSheaf J AddCommGrpCat.{u + 1}
  have h : ∀ P, j.essImage (L.obj P) := fun P ↦
    small_sheaf_lift J _ (fun U ↦ small_sections J tests P U.unop)
  let G := Functor.essImage.liftFunctor L j h
  let e : G ⋙ j ≅ L := Functor.essImage.liftFunctorCompIso L j h
  let adj : G ⊣ sheafToPresheaf J AddCommGrpCat.{u} :=
    (sheafificationAdjunction J _).restrictFullyFaithful
      (Functor.FullyFaithful.ofFullyFaithful i) (Functor.FullyFaithful.ofFullyFaithful j)
      e.symm (Iso.refl _)
  have : PreservesFiniteLimits (G ⋙ j) := preservesFiniteLimits_of_natIso e.symm
  have : PreservesFiniteLimits G := preservesFiniteLimits_of_reflects_of_preserves G j
  refine ⟨HasSheafify.mk' J _ adj, ⟨fun {P Q} f ↦ ?_⟩⟩
  rw [J.W_iff_isIso_map_of_adjunction adj, ← isIso_iff_of_reflects_iso _ j,
    ← locallyBijective_ulift J f, J.W_iff]
  exact NatIso.isIso_map_iff e f

end Sheafification

section Charts

variable {X : SourceSpace.{u}} {U V : EtaleChart X}

private lemma chart_ext {f g : U ⟶ V} (h : f.schemeMap = g.schemeMap) : f = g := by
  cases f
  cases g
  congr 1

private lemma etale_comp_chart (U : EtaleChart X) {Y : Scheme.{u}} (f : Y ⟶ U.scheme)
    [Etale f] : IsRepresentablyEtale (X := X) (represented.map f ≫ U.map) := by
  intro Z b
  obtain ⟨P, hP⟩ := U.etale Z b
  have h : IsPullback (represented.map P.fst) (represented.map P.snd) U.map b := by
    have := P.comparison_iso
    exact IsPullback.of_iso_pullback ⟨P.commutes⟩ (asIso P.comparison)
      (pullback.lift_fst ..) (pullback.lift_snd ..)
  have : PreservesLimitsOfShape WalkingCospan represented.{u} :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (Scheme.fppfTopology.{u}.uliftYoneda.{u + 1}))
  have hp := ((IsPullback.of_hasPullback f P.fst).map represented).paste_vert h
  rw [← Functor.map_comp] at hp
  let Q : SchemeFibreSquare (represented.map f ≫ U.map) b :=
    ⟨_, pullback.fst f P.fst, pullback.snd f P.fst ≫ P.snd, hp.w⟩
  have hi : Q.comparison = hp.isoPullback.hom := by
    apply pullback.hom_ext <;> simp [SchemeFibreSquare.comparison, Q]
  refine ⟨⟨Q, by rw [hi]; infer_instance⟩, ?_⟩
  change Etale (pullback.snd f P.fst ≫ P.snd)
  infer_instance

private def chartOver (U : EtaleChart X) {Y : Scheme.{u}} (f : Y ⟶ U.scheme) [Etale f] :
    EtaleChart X := ⟨Y, represented.map f ≫ U.map, etale_comp_chart U f⟩

private def chartArrow (U : EtaleChart X) {Y : Scheme.{u}} (f : Y ⟶ U.scheme) [Etale f] :
    chartOver U f ⟶ U := ⟨f, rfl⟩

private lemma map_mem_iff (S : Sieve U) (f : V ⟶ U) :
    S.functorPushforward (chartForget X) f.schemeMap ↔ S f := by
  constructor
  · rintro ⟨W, g, k, hg, hk⟩
    change V.scheme ⟶ W.scheme at k
    change f.schemeMap = k ≫ g.schemeMap at hk
    let a : V ⟶ W := ⟨k, by rw [← g.commutes, ← Category.assoc, ← Functor.map_comp,
      ← hk, f.commutes]⟩
    rw [show f = a ≫ g from chart_ext hk]
    exact S.downward_closed hg a
  · exact fun hf ↦ ⟨V, f, 𝟙 _, hf, (Category.id_comp _).symm⟩

private lemma push_pullback_mem {S : Sieve U}
    (hS : S.functorPushforward (chartForget X) ∈ Scheme.etaleTopology U.scheme) (f : V ⟶ U) :
    (S.pullback f).functorPushforward (chartForget X) ∈ Scheme.etaleTopology V.scheme := by
  obtain ⟨𝒰, h𝒰⟩ := Scheme.mem_grothendieckTopology_iff.mp
    (Scheme.etaleTopology.pullback_stable f.schemeMap hS)
  refine Scheme.mem_grothendieckTopology_iff.mpr ⟨𝒰, ?_⟩
  rintro _ _ ⟨i⟩
  apply (map_mem_iff _ (chartArrow V (𝒰.f i))).mpr
  exact (map_mem_iff S (chartArrow V (𝒰.f i) ≫ f)).mp (h𝒰 _ _ ⟨i⟩)

private lemma separated_on_chart (P : Sheaf Scheme.etaleTopology.{u} (Type (u + 1)))
    {S : Sieve U} (hS : S.functorPushforward (chartForget X) ∈ Scheme.etaleTopology U.scheme) :
    Presieve.IsSeparatedFor ((chartForget X).op ⋙ P.obj) S.arrows := by
  intro x s t hs ht
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp P.property).isSeparated _ hS).ext
  rintro Y _ ⟨W, g, k, hg, rfl⟩
  change Y ⟶ W.scheme at k
  change P.obj.map (k ≫ g.schemeMap).op s = P.obj.map (k ≫ g.schemeMap).op t
  rw [op_comp, Functor.map_comp]
  exact congrArg (P.obj.map k.op) ((hs g hg).trans (ht g hg).symm)

private lemma sheaf_on_chart_cover (P : Sheaf Scheme.etaleTopology.{u} (Type (u + 1)))
    (U : EtaleChart X) (𝒰 : U.scheme.Cover (Scheme.precoverage @Etale)) :
    Presieve.IsSheafFor ((chartForget X).op ⋙ P.obj)
      (Presieve.ofArrows _ fun i ↦ chartArrow U (𝒰.f i)) := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp P.property _ 𝒰.mem_grothendieckTopology
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate,
    Presieve.isSheafFor_arrows_iff_pullbacks] at h
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  apply h x
  intro i j
  let p := pullback.fst (𝒰.f i) (𝒰.f j)
  let q := pullback.snd (𝒰.f i) (𝒰.f j)
  have hpq : p ≫ 𝒰.f i = q ≫ 𝒰.f j := pullback.condition
  let W := chartOver U (p ≫ 𝒰.f i)
  let l : W ⟶ chartOver U (𝒰.f i) := ⟨p, by
    change represented.map p ≫ represented.map (𝒰.f i) ≫ _ = represented.map _ ≫ _
    rw [Functor.map_comp, Category.assoc]⟩
  let r : W ⟶ chartOver U (𝒰.f j) := ⟨q, by
    change represented.map q ≫ represented.map (𝒰.f j) ≫ _ = represented.map _ ≫ _
    rw [hpq, Functor.map_comp, Category.assoc]⟩
  exact hx i j W l r (chart_ext hpq)

private lemma chart_cover_of_pushforward {S : Sieve U}
    (hS : S.functorPushforward (chartForget X) ∈ Scheme.etaleTopology U.scheme) :
    S ∈ smallEtaleTopology X U := by
  apply Sheaf.mem_finestTopology_of_forall_isSheafFor
  rintro _ ⟨P, rfl⟩ V f
  obtain ⟨𝒰, h𝒰⟩ := Scheme.mem_grothendieckTopology_iff.mp (push_pullback_mem hS f)
  let T := Sieve.ofArrows _ fun i ↦ chartArrow V (𝒰.f i)
  have hT : T.functorPushforward (chartForget X) ∈ Scheme.etaleTopology V.scheme := by
    refine Scheme.mem_grothendieckTopology_iff.mpr ⟨𝒰, ?_⟩
    rintro _ _ ⟨i⟩
    exact (map_mem_iff T (chartArrow V (𝒰.f i))).mpr (Sieve.le_generate _ _ _ ⟨i⟩)
  apply Presieve.isSheafFor_subsieve_aux _ (S := T)
  · apply (Sieve.generate_le_iff _ (S.pullback f)).mpr
    rintro _ _ ⟨i⟩
    exact (map_mem_iff _ (chartArrow V (𝒰.f i))).mp (h𝒰 _ _ ⟨i⟩)
  · exact (Presieve.isSheafFor_iff_generate _).mp (sheaf_on_chart_cover P V 𝒰)
  · exact fun _ g _ ↦ separated_on_chart P (push_pullback_mem hT g)

private lemma affine_tests {S T : Sieve U}
    (hS : S ∈ smallEtaleTopology X U)
    (h : ∀ A : U.scheme.AffineEtale,
      S.functorPushforward (chartForget X) A.hom → T.functorPushforward (chartForget X) A.hom) :
    T ∈ smallEtaleTopology X U := by
  have h' := (CoverPreserving.of_isContinuous (chartForget X)
    ((chartForget X).inducedTopology Scheme.etaleTopology) Scheme.etaleTopology).cover_preserve hS
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Etale) (X := U.scheme)).mp h'
  apply chart_cover_of_pushforward
  apply Scheme.etaleTopology.transitive 𝒰.mem_grothendieckTopology
  rintro _ _ ⟨_, a, _, ⟨i⟩, rfl⟩
  erw [Sieve.pullback_comp]
  apply Scheme.etaleTopology.pullback_stable
  apply Scheme.zariskiTopology_le_etaleTopology
  refine Scheme.mem_grothendieckTopology_iff.mpr ⟨(𝒰.X i).affineOpenCover.openCover, ?_⟩
  rintro _ _ ⟨j⟩
  change (𝒰.X i).affineOpenCover.I₀ at j
  have hf : Etale (𝒰.f i) := 𝒰.map_prop i
  have hj : IsOpenImmersion ((𝒰.X i).affineOpenCover.f j) := (𝒰.X i).affineOpenCover.map_prop j
  exact h (Scheme.AffineEtale.mk ((𝒰.X i).affineOpenCover.f j ≫ 𝒰.f i))
    ((S.functorPushforward (chartForget X)).downward_closed (h𝒰 _ _ ⟨i⟩) _)

private lemma chart_tests (X : SourceSpace.{u}) : SmallCoverTests (smallEtaleTopology X) := by
  intro U
  let E := equivSmallModel.{u} U.scheme.AffineEtale
  let F := Scheme.AffineEtale.Spec U.scheme
  let A (i : SmallModel.{u} U.scheme.AffineEtale) := F.obj (E.inverse.obj i)
  have hA (i : SmallModel.{u} U.scheme.AffineEtale) : Etale (A i).hom := (A i).prop
  refine ⟨SmallModel.{u} U.scheme.AffineEtale, fun i ↦ chartOver U (A i).hom,
    fun i ↦ chartArrow U (A i).hom, fun S T hS ht ↦ affine_tests hS ?_⟩
  intro B hB
  let i := E.functor.obj B
  let e : A i ≅ F.obj B := F.mapIso (E.unitIso.app B).symm
  have hs : S.functorPushforward (chartForget X) (A i).hom := by
    rw [← MorphismProperty.Over.w e.hom]
    exact (S.functorPushforward (chartForget X)).downward_closed hB _
  have hT := (map_mem_iff T (chartArrow U (A i).hom)).mpr
    (ht i ((map_mem_iff S (chartArrow U (A i).hom)).mp hs))
  change T.functorPushforward (chartForget X) (F.obj B).hom
  rw [← MorphismProperty.Over.w e.inv]
  exact (T.functorPushforward (chartForget X)).downward_closed hT _

end Charts

/-- Supply native sheafification/Γ-ring sheaf proofs on the actual space chart site. -/
public theorem native_algebraic_space_site_source (X : SourceSpace.{u}) : SiteSource X where
  isSheaf := by
    let Γ : Sheaf Scheme.etaleTopology.{u} CommRingCat.{u} :=
      ⟨Scheme.Γ, Scheme.isSheaf_globalSections _⟩
    exact (chartForget X).op_comp_isSheaf
      ((chartForget X).inducedTopology Scheme.etaleTopology) Scheme.etaleTopology
      (ModuleObj.underlyingRingSheaf _ Γ)
  sheafify := (small_sheafification _ (chart_tests X)).1
  locallyBijective := (small_sheafification _ (chart_tests X)).2

end

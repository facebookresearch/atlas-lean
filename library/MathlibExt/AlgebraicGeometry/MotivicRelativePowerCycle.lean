/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerDescentModels
import MathlibExt.AlgebraicGeometry.Immersions
import MathlibExt.AlgebraicGeometry.Morphisms.FiberStalk
import MathlibExt.AlgebraicGeometry.SmoothReduced
import MathlibExt.AlgebraicGeometry.VanishingIdeal
import MathlibExt.RingTheory.Flat.KernelOfFlatSurjection
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# The relative power cycle

This module implements `relativePowerCycle`: the diagonal pullback of the descended power cycle,
lifted to the given pullback bundle. Forgetting relativity and composing with the graph of the
bundle map recovers the diagonal cycle with its original coefficients. It keeps the affineness
and normalization hypotheses of the stated request, which the construction does not use.

The generic-point and graph-component arguments adapt `MotivicNativeCircleOrientation`;
the resolution and stalk calculations draw on `RingTheory.LocalRing.FlatTower` and
`AlgebraicGeometry.Morphisms.FiberStalk`, respectively.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
open scoped TensorProduct

section Tor

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private lemma flatTerm (M : ModuleCat.{0} A) [Projective M] [Module.Flat R A] :
    Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj M) := by
  have : Module.Projective A M := (IsProjective.iff_projective _).mpr (inferInstance : Projective M)
  have : Module.Flat A M := Module.Flat.of_projective
  let _ := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := .of_algebraMap_smul fun _ _ => rfl
  exact Module.Flat.trans R A M

-- Restriction along a flat ring map leaves the successive syzygies flat over the base.
private lemma flatCycle (Y : ModuleCat.{0} A) (P : ProjectiveResolution Y) [Module.Flat R A]
    (h : Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj Y)) (n : ℕ) :
    let F := ModuleCat.restrictScalars (algebraMap R A)
    ∃ (T : ModuleCat.{0} R) (π : (F.obj (P.complex.X n)) ⟶ T), Module.Flat R T ∧
      Function.Surjective π.hom ∧ Function.Exact (F.map (P.complex.d (n + 1) n)).hom π.hom := by
  let F := ModuleCat.restrictScalars (algebraMap R A)
  induction n with
  | zero =>
    refine ⟨F.obj Y, F.map (P.π.f 0), h, ?_, ?_⟩
    · exact (ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance
    · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp P.exact₀
  | succ n ih =>
    obtain ⟨T, π, ht, hs, he⟩ := ih
    let d := (F.map (P.complex.d (n + 1) n)).hom
    have : Module.Flat R (F.obj (P.complex.X n)) := flatTerm _
    have hd : Module.Flat R (LinearMap.range d) := by
      rw [← he.linearMap_ker_eq]
      exact Module.Flat.kernel_of_surjective π.hom hs
    refine ⟨ModuleCat.of R (LinearMap.range d),
      ModuleCat.ofHom (X := F.obj (P.complex.X (n + 1))) d.rangeRestrict, hd,
      d.surjective_rangeRestrict, ?_⟩
    rw [LinearMap.exact_iff, ModuleCat.hom_ofHom, LinearMap.ker_rangeRestrict,
      ← LinearMap.exact_iff]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ n)

private lemma exactTensor {M N P Q : ModuleCat.{0} R} (f : M ⟶ N) (g : N ⟶ P) (π : P ⟶ Q)
    (hf : Function.Exact f.hom g.hom) (hg : Function.Exact g.hom π.hom)
    (hπ : Function.Surjective π.hom) [Module.Flat R Q] (K : Type) [AddCommGroup K] [Module R K] :
    Function.Exact (f.hom.lTensor K) (g.hom.lTensor K) := by
  have h : Function.Exact f.hom g.hom.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, hf.linearMap_ker_eq]
  have hi := LinearMap.lTensor_injective_of_exact_of_flat π.hom hπ (LinearMap.range g.hom).subtype
    (LinearMap.range g.hom).subtype_injective (by
      rw [LinearMap.exact_iff, Submodule.range_subtype, hg.linearMap_ker_eq]) K
  have eq : g.hom = (LinearMap.range g.hom).subtype ∘ₗ g.hom.rangeRestrict := rfl
  have h' := lTensor_exact K h g.hom.surjective_rangeRestrict
  rw [eq, LinearMap.lTensor_comp, LinearMap.exact_iff, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.mpr hi, Submodule.comap_bot]
  exact h'.linearMap_ker_eq

private def tensorEquiv (K : Type) [AddCommGroup K] [Module R K] (M : ModuleCat.{0} A) :
    (K ⊗[R] (ModuleCat.restrictScalars (algebraMap R A)).obj M) ≃+ (A ⊗[R] K) ⊗[A] M := by
  letI := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := .of_algebraMap_smul fun _ _ => rfl
  exact (TensorProduct.comm R K M).toAddEquiv.trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M K).symm.toAddEquiv.trans
      (TensorProduct.comm A M _).toAddEquiv)

private lemma tensorSquare (K : Type) [AddCommGroup K] [Module R K]
    {M N : ModuleCat.{0} A} (f : M ⟶ N) :
    let F := ModuleCat.restrictScalars (algebraMap R A)
    let L := ModuleCat.of A (A ⊗[R] K)
    (L ◁ f).hom.toAddMonoidHom.comp (tensorEquiv K M).toAddMonoidHom =
      (tensorEquiv K N).toAddMonoidHom.comp ((F.map f).hom.lTensor K).toAddMonoidHom := by
  intro F L
  apply DFunLike.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
    exact ModuleCat.MonoidalCategory.whiskerLeft_apply L f (1 ⊗ₜ[R] x) y

private lemma torBaseChange (K : Type) [AddCommGroup K] [Module R K]
    (Y : ModuleCat.{0} A) [Module.Flat R A]
    (h : Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj Y)) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{0} A) (n + 1)).obj (ModuleCat.of A (A ⊗[R] K))).obj Y) := by
  let L := ModuleCat.of A (A ⊗[R] K)
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution Y) := HasProjectiveResolution.out
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj ((tensoringLeft _).obj L) (n + 1))
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  obtain ⟨T, π, ht, hs, he⟩ := flatCycle Y P h n
  let F := ModuleCat.restrictScalars (algebraMap R A)
  let f := P.complex.d (n + 2) (n + 1)
  let g := P.complex.d (n + 1) n
  have hf := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ n)
  have heq := Function.Exact.iff_of_ladder_addEquiv
    (tensorEquiv (R := R) K (P.complex.X (n + 2)))
    (tensorEquiv (R := R) K (P.complex.X (n + 1)))
    (tensorEquiv (R := R) K (P.complex.X n))
    (f₁₂ := ((F.map f).hom.lTensor K).toAddMonoidHom)
    (f₂₃ := ((F.map g).hom.lTensor K).toAddMonoidHom)
    (g₁₂ := (L ◁ f).hom.toAddMonoidHom) (g₂₃ := (L ◁ g).hom.toAddMonoidHom)
    (tensorSquare (R := R) K f) (tensorSquare (R := R) K g)
  exact heq.mpr (exactTensor (F.map f) (F.map g) π hf he hs K)

-- Over the graph, the composite R → A → T is an isomorphism. The other module is
-- obtained by base change from the residue field of R.
omit [Algebra R A] in
private lemma sectionTor {S T : Type} [CommRing S] [CommRing T] [IsLocalRing R]
    (p : R →+* A) (i : A →+* S) (j : A →+* T) (hp : p.Flat)
    (hi : Function.Surjective i) (he : RingHom.ker i = Ideal.map p (IsLocalRing.maximalIdeal R))
    (hj : Function.Bijective (j.comp p)) :
    Module.length A (((Tor (ModuleCat.{0} A) 0).obj (ringModule i)).obj (ringModule j)) = 1 ∧
      ∀ n : ℕ, IsZero
        (((Tor (ModuleCat.{0} A) (n + 1)).obj (ringModule i)).obj (ringModule j)) := by
  let _ := p.toAlgebra
  let _ := i.toAlgebra
  let _ := j.toAlgebra
  let _ := (j.comp p).toAlgebra
  have : Module.Flat R A := hp
  let I := IsLocalRing.maximalIdeal R
  let e : S ≃ₗ[A] A ⊗[R] (R ⧸ I) :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A S) hi).symm.toLinearEquiv ≪≫ₗ
      Submodule.quotEquivOfEq _ _ he ≪≫ₗ
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).toLinearEquiv
  let b : R ≃ₗ[R] T := LinearEquiv.ofBijective (Algebra.linearMap R T) hj
  have : IsScalarTower R A T := .of_algebraMap_eq' rfl
  let Y := ringModule j
  have hb : Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj Y) :=
    Module.Flat.of_linearEquiv b.symm
  constructor
  · let Z := ringModule i
    let u : (((Tor (ModuleCat.{0} A) 0).obj Z).obj Y) ≅ Z ⊗ Y :=
      ((tensoringLeft (ModuleCat A)).obj Z).leftDerivedZeroIsoSelf.app Y
    let v : (S ⊗[A] T) ≃ₗ[A] T ⊗[A] (A ⊗[R] (R ⧸ I)) :=
      TensorProduct.comm A S T ≪≫ₗ TensorProduct.congr (.refl _ _) e
    let w := v ≪≫ₗ TensorProduct.AlgebraTensorModule.cancelBaseChange R A A T (R ⧸ I)
    have hj' : Function.Surjective (algebraMap A T) := by
      intro t
      obtain ⟨r, rfl⟩ := hj.2 t
      exact ⟨p r, rfl⟩
    refine u.toLinearEquiv.length_eq.trans (w.length_eq.trans ?_)
    rw [Module.length_eq_of_surjective (R := T) hj',
      ← Module.length_eq_of_surjective (R := T) (S := R) hj.2]
    have : IsSimpleModule R (R ⧸ I) := isSimpleModule_iff_isCoatom.mpr
      (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal R))
    exact ((TensorProduct.congr b.symm (LinearEquiv.refl R (R ⧸ I)) ≪≫ₗ
      TensorProduct.lid R (R ⧸ I)).length_eq).trans (Module.length_eq_one _ _)
  · intro n
    exact (torBaseChange (R ⧸ I) Y hb n).of_iso
      (((Tor (ModuleCat.{0} A) (n + 1)).mapIso e.toModuleIso).app Y)

end Tor

open _root_.AlgebraicGeometry IsLocalRing TopologicalSpace
open IsClosedImmersion (existsUnique_comp_eq_of_range_subset_of_isReduced
  exists_iso_hom_comp_eq_of_range_eq)

private lemma kernel_factor {Z W X : Scheme.{0}} (i : Z ⟶ X) (j : W ⟶ X)
    [IsClosedImmersion i] (u : W ⟶ Z) (e : u ≫ i = j) (z : Z) (w : W) (h : j w = i z) :
    RingHom.ker (i.stalkMap z).hom ≤ RingHom.ker
      ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ j.stalkMap w).hom := by
  subst j
  obtain rfl : u w = z := (IsPreimmersion.isEmbedding i).injective h
  simp only [Scheme.Hom.stalkMap_comp, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl]
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  exact (congrArg (u.stalkMap w).hom ha).trans (map_zero _)

-- At a point above the generic point of the closed support, the pulled-back ideal
-- is exactly the ideal of the fiber.
private lemma kernel_left {Z B G S : Scheme.{0}} (i : Z ⟶ B) (l : Z ⟶ G) (p : B ⟶ S)
    (a : G ⟶ S) [IsClosedImmersion i] [IsClosedImmersion a] (sq : IsPullback i l p a)
    (z : Z) (hg : IsField (G.presheaf.stalk (l z))) :
    RingHom.ker (i.stalkMap z).hom =
      Ideal.map (p.stalkMap (i z)).hom (maximalIdeal (S.presheaf.stalk (p (i z)))) := by
  have hw : a (l z) = p (i z) := congrArg (fun f : Z ⟶ S => f z) sq.w.symm
  apply le_antisymm
  · let s := a (l z)
    have : AlgebraicGeometry.IsReduced (Spec (S.residueField s)) :=
      (affine_isReduced_iff _).mpr inferInstance
    have hr : Set.range (S.fromSpecResidueField s) ⊆ Set.range a := by
      rw [Scheme.range_fromSpecResidueField]
      exact Set.singleton_subset_iff.mpr ⟨l z, rfl⟩
    obtain ⟨v, hv, _⟩ := existsUnique_comp_eq_of_range_subset_of_isReduced a
      (S.fromSpecResidueField s) hr
    obtain ⟨w, he⟩ : i z ∈ Set.range (p.fiberι s) := by
      rw [p.range_fiberι]
      exact hw.symm
    let u := sq.lift (p.fiberι s) (p.fiberToSpecResidueField s ≫ v)
      (by rw [Category.assoc, hv, p.fiber_fac])
    rw [← FiberStalk.ker_stalkMap_fiberι_eq p s (i z) hw.symm w he]
    exact kernel_factor i _ u (sq.lift_fst _ _ _) z w he
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    have hs := FiberStalk.stalkMap_square i l p a sq.w.symm z (i z) rfl hw
    simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp] at hs
    have h' : maximalIdeal (G.presheaf.stalk (l z)) = ⊥ := isField_iff_maximalIdeal_eq.mp hg
    let e := S.presheaf.stalkCongr (.of_eq hw.symm)
    have hm := map_nonunit (a.stalkMap (l z)).hom _
      (@map_nonunit _ _ _ _ _ _ _ (isLocalHom_of_iso e) b hb)
    rw [h', Ideal.mem_bot] at hm
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (p.stalkMap (i z) ≫ i.stalkMap z).hom b = 0
    rw [← hs]
    exact (congrArg (l.stalkMap z).hom hm).trans (map_zero _)

private lemma section_bijective {W X S : Scheme.{0}} (j : W ⟶ X) (p : X ⟶ S)
    [IsOpenImmersion (j ≫ p)] (w : W) (x : X) (h : x = j w) :
    Function.Bijective (((eqToHom (congrArg X.presheaf.stalk h)) ≫
      j.stalkMap w).hom.comp (p.stalkMap x).hom) := by
  subst x
  have : IsIso ((j ≫ p).stalkMap w) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at this
  exact ConcreteCategory.bijective_of_isIso (p.stalkMap (j w) ≫ j.stalkMap w)

private lemma openOfRange {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    [AlgebraicGeometry.IsReduced Z] [AlgebraicGeometry.IsReduced X]
    (h : IsOpen (Set.range i)) : IsOpenImmersion i := by
  let V : X.Opens := ⟨_, h⟩
  have hr : Set.range V.ι = Set.range i := V.range_ι
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [hr]; exact i.isClosedEmbedding.isClosed_range)
  have : AlgebraicGeometry.IsReduced V.toScheme := isReduced_of_isOpenImmersion V.ι
  obtain ⟨e, he⟩ := exists_iso_hom_comp_eq_of_range_eq i V.ι hr.symm
  rw [← he]
  infer_instance

private lemma isoOverRange {Z X Y T : Scheme.{0}} (a : Z ⟶ Y) (i : X ⟶ Y) (u : T ⟶ Z)
    (v : T ⟶ X) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced Z]
    (sq : IsPullback u v a i) (h : Set.range a ⊆ Set.range i) : IsIso u := by
  obtain ⟨w, hw, _⟩ := existsUnique_comp_eq_of_range_subset_of_isReduced i a h
  have : Mono u := sq.mono_fst_of_mono
  exact ⟨sq.lift (𝟙 Z) w (by rw [Category.id_comp, hw]),
    by rw [← cancel_mono u, Category.assoc, sq.lift_fst, Category.comp_id, Category.id_comp],
    sq.lift_fst _ _ _⟩

variable {k : Type} [Field k] {U X Y : SmoothScheme k}

private abbrev src (g : Generator U X) :=
  g.presentation.inclusion ≫ pullback.fst U.scheme.hom X.scheme.hom

private abbrev dst (g : Generator U X) :=
  g.presentation.inclusion ≫ pullback.snd U.scheme.hom X.scheme.hom

-- Each graph presentation projects isomorphically onto one clopen component.
private lemma graphData (f : X ⟶ Y) (D : GraphGeometry f)
    (c : irreducibleComponents X.scheme.left) :
    dst (D.image c) = src (D.image c) ≫ f.left ∧
    Set.range (src (D.image c)) = c.val ∧ IsClosedImmersion (src (D.image c)) ∧
    IsOpenImmersion (src (D.image c)) := by
  let g := D.image c
  let p := pullback.fst X.scheme.hom Y.scheme.hom
  have h : graphMap f ≫ p = 𝟙 _ := pullback.lift_fst _ _ _
  have : IsClosedImmersion (graphMap f ≫ p) := by rw [h]; infer_instance
  have := IsClosedImmersion.of_comp (graphMap f) p
  have hr : Set.range g.presentation.inclusion = graphMap f '' c.val := by
    rw [g.presentation.support_eq, D.image_eq]
    have hz := (genericPoints.isGenericPoint_ofComponent c).image (graphMap f).continuous
    exact hz.def.trans
      ((graphMap f).isClosedMap _ (isClosed_of_mem_irreducibleComponents _ c.2)).closure_eq
  obtain ⟨r, e, _⟩ := existsUnique_comp_eq_of_range_subset_of_isReduced (graphMap f)
    g.presentation.inclusion (hr.le.trans (Set.image_subset_range _ _))
  have es : src g = r := by
    unfold src
    rw [← e, Category.assoc, h, Category.comp_id]
  have et : dst g = r ≫ f.left := by
    unfold dst
    rw [← e, Category.assoc, graphMap, pullback.lift_snd]
  have hs : Set.range (src g) = c.val := by
    change Set.range (p ∘ g.presentation.inclusion) = _
    rw [Set.range_comp, hr, Set.image_image]
    change (graphMap f ≫ p) '' c.val = c.val
    rw [h]; exact Set.image_id _
  have : IsClosedImmersion (r ≫ graphMap f) := by rw [e]; infer_instance
  have : IsClosedImmersion (src g) := es.symm ▸ IsClosedImmersion.of_comp r (graphMap f)
  have := X.noetherian
  have : AlgebraicGeometry.IsReduced X.scheme.left := isReduced_of_smooth_over_field X.smooth
  refine ⟨et.trans (congrArg (· ≫ f.left) es.symm), hs, inferInstance, openOfRange (src g) ?_⟩
  obtain ⟨x, hx⟩ := g.presentation.component
  rw [show Set.range (src g) = connectedComponent x from hx]
  let S := {s ∈ irreducibleComponents X.scheme.left | s ⊆ (connectedComponent x)ᶜ}
  have hs' : (connectedComponent x)ᶜ = ⋃₀ S := by
    ext y
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
        mem_irreducibleComponent⟩
      intro z hz hzx
      apply hy
      rw [connectedComponent_eq hzx]
      have hir := (irreducibleComponent_mem_irreducibleComponents y).1.2
      exact hir.isPreconnected.subset_connectedComponent hz mem_irreducibleComponent
    · rintro ⟨s, hs, hys⟩
      exact hs.2 hys
  rw [← isClosed_compl_iff, hs', Set.sUnion_eq_biUnion]
  have hfin : S.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  exact hfin.isClosed_biUnion fun s hs => isClosed_of_mem_irreducibleComponents s hs.1

private abbrev triFst (U X Y : SmoothScheme k) :=
  pullback.fst (pullback.snd U.scheme.hom X.scheme.hom) (pullback.fst X.scheme.hom Y.scheme.hom)

private abbrev triSnd (U X Y : SmoothScheme k) :=
  pullback.snd (pullback.snd U.scheme.hom X.scheme.hom) (pullback.fst X.scheme.hom Y.scheme.hom)

private abbrev toLeft (g : Generator U X) (h : Generator X Y) :=
  pullback.fst (leftInclusion g) (rightInclusion h) ≫
    pullback.fst g.presentation.inclusion (triFst U X Y)

private abbrev toRight (g : Generator U X) (h : Generator X Y) :=
  pullback.snd (leftInclusion g) (rightInclusion h) ≫
    pullback.fst h.presentation.inclusion (triSnd U X Y)

private lemma rightSquare (U : SmoothScheme k) (h : Generator X Y) :
    IsPullback (rightInclusion (U := U) h ≫ triFst U X Y)
      (pullback.fst h.presentation.inclusion (triSnd U X Y))
      (pullback.snd U.scheme.hom X.scheme.hom) (src h) :=
  (IsPullback.of_hasPullback h.presentation.inclusion (triSnd U X Y)).flip.paste_horiz
    (IsPullback.of_hasPullback _ _)

private lemma compSquare (g : Generator U X) (h : Generator X Y) :
    IsPullback (toLeft g h) (toRight g h) (dst g) (src h) := by
  have sq := (IsPullback.of_hasPullback (leftInclusion g) (rightInclusion h)).paste_horiz
    (IsPullback.of_hasPullback g.presentation.inclusion (triFst U X Y))
  exact sq.paste_vert (rightSquare U h)

private lemma compFst {g : Generator U X} {h : Generator X Y} (p : CompositionProjection g h) :
    p.map ≫ pullback.fst U.scheme.hom Y.scheme.hom = toLeft g h ≫ src g := by
  rw [p.fst_eq]
  simp only [src, toLeft, Category.assoc, leftInclusion, triFst, pullback.condition_assoc]

private lemma compSnd {g : Generator U X} {h : Generator X Y} (p : CompositionProjection g h) :
    p.map ≫ pullback.snd U.scheme.hom Y.scheme.hom = toRight g h ≫ dst h := by
  rw [p.snd_eq]
  simp only [dst, toRight, Category.assoc, rightInclusion, triSnd, pullback.condition_assoc]

private lemma eulerAtSection {Z W X S G : Scheme.{0}}
    (i : Z ⟶ X) (j : W ⟶ X) (p : X ⟶ S) (l : Z ⟶ G) (a : G ⟶ S)
    [IsClosedImmersion i] [IsClosedImmersion a] [Flat p] [IsOpenImmersion (j ≫ p)]
    (sq : IsPullback i l p a) (t : intersectionScheme i j)
    (ht : IsField (G.presheaf.stalk (l (pullback.fst i j t)))) (D : LocalTorBounds i j t) :
    D.euler = 1 := by
  let x := intersectionPoint i j t
  have h := sectionTor (p.stalkMap x).hom (i.stalkMap (pullback.fst i j t)).hom
    ((eqToHom (congrArg X.presheaf.stalk (intersectionPointEq i j t))) ≫
      j.stalkMap (pullback.snd i j t)).hom (Flat.stalkMap p x) (i.stalkMap_surjective _)
    (kernel_left i l p a sq _ ht) (section_bijective j p _ _ (intersectionPointEq i j t))
  have h0 : Module.length (intersectionRing i j t) (intersectionTor i j t 0) = 1 := h.1
  have hu : 0 < D.bound := by
    by_contra! hle
    have := ModuleCat.isZero_iff_subsingleton.mp (D.vanishes 0 hle)
    exact zero_ne_one ((Module.length_eq_zero (R := intersectionRing i j t)).symm.trans h0)
  unfold LocalTorBounds.euler
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hu)]
  · simp only [h0, ENat.toNat_one, pow_zero, Nat.cast_one, one_mul]
  · rintro (_ | n) _ hn
    · exact (hn rfl).elim
    · have : Subsingleton (intersectionTor i j t (n + 1)) :=
        ModuleCat.isZero_iff_subsingleton.mp (h.2 n)
      rw [Module.length_eq_zero, ENat.toNat_zero, Nat.cast_zero, mul_zero]

private lemma graphEuler {g : Generator U X} {h : Generator X Y}
    [IsOpenImmersion (src h)] [IsIso (toLeft g h)] (D : CompositionGeometry g h)
    (c : irreducibleComponents (compositionScheme g h)) : (D.tor c).euler = 1 := by
  let p := triFst U X Y
  have : IsOpenImmersion (rightInclusion (U := U) h ≫ p) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (rightSquare U h).flip inferInstance
  have : Flat p := by dsimp only [p, triFst]; infer_instance
  let i := leftInclusion (Y := Y) g
  have : IsClosedImmersion i := by dsimp only [i, leftInclusion]; infer_instance
  refine eulerAtSection i (rightInclusion h) p _ g.presentation.inclusion
    (IsPullback.of_hasPullback g.presentation.inclusion p).flip _ ?_ (D.tor c)
  let q := toLeft g h
  let t := c.2.1.genericPoint
  change IsField (g.presentation.scheme.presheaf.stalk (q t))
  apply isField_stalk_of_closure_mem_irreducibleComponents
  have : IsIntegral (compositionScheme g h) := IsIntegral.of_isIso (inv q)
  have ht : IsGenericPoint t (Set.univ : Set (compositionScheme g h)) := by
    have hc : c.val = Set.univ := by
      simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using c.property
    exact (genericPoints.isGenericPoint_ofComponent c).def.trans hc
  have hr : Set.range q = Set.univ := q.homeomorph.surjective.range_eq
  rw [(ht.image q.continuous).def, Set.image_univ, hr, closure_univ,
    irreducibleComponents_eq_singleton]
  exact Set.mem_singleton _

private lemma generator_eq {g h : Generator U X}
    (e : (g.support : Set (productScheme U X)) = h.support) : g = h := by
  have eh : g.support = h.support := SetLike.coe_injective e
  cases g; cases h; congr

-- On the component met by the support, both the Tor multiplicity and the degree are one.
private lemma graphAtom {g : Generator U X} {h : Generator X Y} [IsOpenImmersion (src h)]
    [IsIso (toLeft g h)] (D : CompositionGeometry g h)
    (b : Generator U Y) (v : g.presentation.scheme ⟶ b.presentation.scheme) [IsIso v]
    (f : X ⟶ Y) (hs : src g = v ≫ src b) (ht : dst g ≫ f.left = v ≫ dst b)
    (hh : dst h = src h ≫ f.left) : D.cycle = generatorCycle b := by
  let P := D.projection
  have eq : P.map = toLeft g h ≫ v ≫ b.presentation.inclusion := by
    apply pullback.hom_ext
    · rw [compFst, hs]; simp only [Category.assoc, src]
    · rw [compSnd, hh, ← Category.assoc, ← (compSquare g h).w, Category.assoc, ht]
      simp only [Category.assoc, dst]
  have : IsClosedImmersion D.projection.map := by
    change IsClosedImmersion P.map
    rw [eq]; infer_instance
  have : IsIntegral (compositionScheme g h) := IsIntegral.of_isIso (inv (toLeft g h))
  let _ : Unique (irreducibleComponents (compositionScheme g h)) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  let c : irreducibleComponents (compositionScheme g h) := default
  have hc : c.val = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using c.property
  have e : D.image c = b := by
    apply generator_eq
    refine (D.image_eq c).trans ?_
    have hgen : IsGenericPoint c.2.1.genericPoint (Set.univ : Set (compositionScheme g h)) :=
      (genericPoints.isGenericPoint_ofComponent c).def.trans hc
    have he := (hgen.image P.map.continuous).def
    rw [Set.image_univ, P.map.isClosedEmbedding.isClosed_range.closure_eq] at he
    refine he.trans ?_
    rw [eq, ← Category.assoc]
    change Set.range (b.presentation.inclusion ∘ (toLeft g h ≫ v)) = _
    have hr : Set.range (toLeft g h ≫ v) = Set.univ :=
      (toLeft g h ≫ v).homeomorph.surjective.range_eq
    rw [Set.range_comp, hr, Set.image_univ, b.presentation.support_eq]
  simp only [CompositionGeometry.cycle, Fintype.sum_unique, graphEuler, one_mul,
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, Nat.cast_one, one_smul]
  exact congrArg generatorCycle e

open MathlibExt.AlgebraicGeometry
open MotivicFinitePowerCycles MotivicPowerDescentModels

private lemma graphComponent (f : X ⟶ Y) (D : GraphGeometry f)
    (c : irreducibleComponents X.scheme.left) (x : X.scheme.left) (hx : x ∈ c.val) :
    Set.range (src (D.image c)) = connectedComponent x := by
  obtain ⟨u, hu⟩ := (D.image c).presentation.component
  have he : Set.range (src (D.image c)) = connectedComponent u := hu
  rw [he]
  apply connectedComponent_eq
  rwa [← he, (graphData f D c).2.1]

-- Every other graph component gives an empty intersection.
private lemma compGraph (g : Generator U X) (b : Generator U Y) (f : X ⟶ Y)
    (v : g.presentation.scheme ⟶ b.presentation.scheme) [IsIso v]
    (hs : src g = v ≫ src b) (ht : dst g ≫ f.left = v ≫ dst b)
    (D : CompositionSystem k) (G : GraphSystem k)
    [Fintype (irreducibleComponents X.scheme.left)] :
    (∑ c : irreducibleComponents X.scheme.left,
      (D.geometry _ _ _ g ((G.geometry _ _ f).image c)).cycle) = generatorCycle b := by
  classical
  let F := G.geometry _ _ f
  let x := dst g (Classical.arbitrary g.presentation.scheme)
  let c : irreducibleComponents X.scheme.left :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have he := graphComponent f F c x mem_irreducibleComponent
  have hr : Set.range (dst g) ⊆ Set.range (src (F.image c)) := by
    rw [he]
    exact (isPreconnected_range (dst g).continuous).subset_connectedComponent (Set.mem_range_self _)
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · obtain ⟨hh, _, hc, ho⟩ := graphData f F c
    have := isoOverRange _ _ _ _ (compSquare g (F.image c)) hr
    exact graphAtom _ b v f hs ht hh
  · intro d _ hd
    let h := F.image d
    have : IsEmpty (compositionScheme g h) := by
      constructor
      intro t
      let y := dst g (toLeft g h t)
      have hc : y ∈ c.val := (graphData f F c).2.1 ▸ hr (Set.mem_range_self _)
      have hy : y ∈ d.val := by
        rw [← (graphData f F d).2.1]
        exact ⟨toRight g h t, congrArg (fun a : compositionScheme g h ⟶ X.scheme.left => a t)
          (compSquare g h).w.symm⟩
      apply hd
      apply Subtype.ext
      rw [← (graphData f F d).2.1, ← (graphData f F c).2.1,
        graphComponent f F d y hy, graphComponent f F c y hc]
    have : IsEmpty (irreducibleComponents (compositionScheme g h)) :=
      ⟨fun z => isEmptyElim z.2.1.genericPoint⟩
    exact Finset.sum_of_isEmpty _

variable {R : Type 1} [CommRing R]

private lemma graphCoeff (G : GraphSystem k) (f : X ⟶ Y)
    [Fintype (irreducibleComponents X.scheme.left)] : coefficientGraph G R f =
      ∑ c : irreducibleComponents X.scheme.left, Finsupp.single ((G.geometry _ _ f).image c) 1 := by
  unfold coefficientGraph graphCycle GraphGeometry.cycle cycleWithCoefficient
  rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [Finsupp.single_add])]
  refine Finset.sum_congr (by ext; simp) fun c _ => ?_
  rw [generatorCycle, Finsupp.sum_single_index (by simp), Int.cast_one, mul_one]

private lemma coeffSum {ι : Type*} [Fintype ι] (f : ι → Cycles U Y) (r : R) :
    cycleWithCoefficient R (∑ i, f i) r = ∑ i, cycleWithCoefficient R (f i) r := by
  unfold cycleWithCoefficient
  rw [Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul, Finsupp.single_add])]

private lemma coeffAdd (z : Cycles U Y) (s t : R) :
    cycleWithCoefficient R z (s + t) = cycleWithCoefficient R z s + cycleWithCoefficient R z t := by
  simp only [cycleWithCoefficient, mul_add, Finsupp.single_add, Finsupp.sum_add]

private lemma coeffZero (z : Cycles U Y) : cycleWithCoefficient R z 0 = 0 := by
  simp [cycleWithCoefficient]

private lemma pushSingle (g : Generator U X) (b : Generator U Y) (f : X ⟶ Y)
    (v : g.presentation.scheme ⟶ b.presentation.scheme) [IsIso v]
    (hs : src g = v ≫ src b) (ht : dst g ≫ f.left = v ≫ dst b)
    (D : CompositionSystem k) (G : GraphSystem k) (t : R) :
    composeCoefficient D R (Finsupp.single g t) (coefficientGraph G R f) = Finsupp.single b t := by
  classical
  have := X.noetherian
  have : Finite (irreducibleComponents X.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let _ := Fintype.ofFinite (irreducibleComponents X.scheme.left)
  unfold composeCoefficient
  rw [Finsupp.sum_single_index (by simp [coeffZero]), graphCoeff,
    ← Finsupp.sum_finsetSum_index (by simp [coeffZero]) (by simp [mul_add, coeffAdd])]
  let T := fun c => (D.geometry _ _ _ g ((G.geometry _ _ f).image c)).cycle
  refine Eq.trans (b := ∑ c, cycleWithCoefficient R (T c) t) ?_ ?_
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finsupp.sum_single_index (by simp [coeffZero]), mul_one]
  · rw [← coeffSum, show (∑ c, T c) = _ from compGraph g b f v hs ht D G,
      cycleWithCoefficient, generatorCycle, Finsupp.sum_single_index (by simp), Int.cast_one,
      one_mul]

private lemma pushSum {ι : Type*} (s : Finset ι) (a : ι → CoefficientCycles U X R)
    (D : CompositionSystem k) (b : CoefficientCycles X Y R) :
    composeCoefficient D R (∑ i ∈ s, a i) b = ∑ i ∈ s, composeCoefficient D R (a i) b := by
  unfold composeCoefficient
  rw [Finsupp.sum_finsetSum_index (by simp [coeffZero])
    (by simp [add_mul, coeffAdd, Finsupp.sum_add])]

-- The common-base equation descends through the closed diagonal, not just on points.
private lemma overImage {S : SmoothScheme k} (p : U ⟶ S) (q : Y ⟶ S)
    (g : Generator U X) (h : Generator X Y) (D : CompositionGeometry g h)
    (w : toLeft g h ≫ src g ≫ p.left = toRight g h ≫ dst h ≫ q.left)
    (c : irreducibleComponents (compositionScheme g h)) :
    src (D.image c) ≫ p.left = dst (D.image c) ≫ q.left := by
  let a := pullback.fst U.scheme.hom Y.scheme.hom ≫ p.left
  let b := pullback.snd U.scheme.hom Y.scheme.hom ≫ q.left
  let m := pullback.lift (f := S.scheme.hom) (g := S.scheme.hom) a b (by
    simp only [a, b, Category.assoc, Over.w, pullback.condition])
  let d := pullback.diagonal S.scheme.hom
  let t := D.projection.map
  have he : t ≫ m = (t ≫ a) ≫ d := by
    apply pullback.hom_ext
    · simp only [m, d, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · simp only [m, d, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
      unfold a b t
      rw [← Category.assoc, compSnd, ← Category.assoc D.projection.map, compFst,
        Category.assoc (toRight g h), Category.assoc (toLeft g h), w]
  let j := (D.image c).presentation.inclusion
  have hr : Set.range (j ≫ m) ⊆ Set.range d := by
    change Set.range (m ∘ j) ⊆ _
    rw [Set.range_comp, (D.image c).presentation.support_eq, D.image_eq]
    apply Set.image_subset_iff.mpr
    apply closure_minimal _ (d.isClosedEmbedding.isClosed_range.preimage m.continuous)
    apply Set.singleton_subset_iff.mpr
    let x := c.2.1.genericPoint
    exact ⟨(t ≫ a) x, congrArg (fun u : compositionScheme g h ⟶ productScheme S S => u x)
      he.symm⟩
  obtain ⟨u, hu, _⟩ := existsUnique_comp_eq_of_range_subset_of_isReduced d (j ≫ m) hr
  have hu₁ := congrArg (· ≫ pullback.fst S.scheme.hom S.scheme.hom) hu
  have hu₂ := congrArg (· ≫ pullback.snd S.scheme.hom S.scheme.hom) hu
  simp only [m, d, a, b, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
    Category.comp_id, pullback.lift_fst, pullback.lift_snd] at hu₁ hu₂
  simp only [src, dst, Category.assoc]
  exact hu₁.symm.trans hu₂

private lemma preOver {S : SmoothScheme k} (p : X ⟶ S) (q : Y ⟶ S)
    (f : U ⟶ X) (D : CompositionSystem k) (G : GraphSystem k)
    (w : CoefficientCycles X Y R)
    (hw : ∀ h, w h ≠ 0 → src h ≫ p.left = dst h ≫ q.left)
    (b : Generator U Y) (hb : composeCoefficient D R (coefficientGraph G R f) w b ≠ 0) :
    src b ≫ f.left ≫ p.left = dst b ≫ q.left := by
  classical
  have := U.noetherian
  have : Finite (irreducibleComponents U.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let _ := Fintype.ofFinite (irreducibleComponents U.scheme.left)
  unfold composeCoefficient at hb
  rw [graphCoeff, ← Finsupp.sum_finsetSum_index (by simp [coeffZero])
    (by simp [add_mul, coeffAdd, Finsupp.sum_add])] at hb
  obtain ⟨c, _, hc⟩ := Finsupp.mem_support_finsetSum b (Finsupp.mem_support_iff.mpr hb)
  rw [Finsupp.sum_single_index (by simp [coeffZero]), Finsupp.sum] at hc
  obtain ⟨h, hh, he⟩ := Finsupp.mem_support_finsetSum b hc
  let g := (G.geometry _ _ f).image c
  let B := D.geometry _ _ _ g h
  rw [cycleWithCoefficient, Finsupp.sum] at he
  obtain ⟨e, he', he''⟩ := Finsupp.mem_support_finsetSum b he
  have eb : b = e := by
    by_contra hn
    simpa [Finsupp.single_eq_of_ne hn] using (Finsupp.mem_support_iff.mp he'')
  subst e
  change b ∈ B.cycle.support at he'
  unfold CompositionGeometry.cycle at he'
  obtain ⟨z, _, hz⟩ := Finsupp.mem_support_finsetSum b he'
  have ez : b = B.image z := by
    by_contra hn
    simpa [generatorCycle, Finsupp.single_eq_of_ne hn] using (Finsupp.mem_support_iff.mp hz)
  rw [ez]
  apply overImage (f ≫ p) q g h B
  change toLeft g h ≫ src g ≫ f.left ≫ p.left = _
  rw [← Category.assoc (src g), ← (graphData f (G.geometry _ _ f) c).1,
    ← Category.assoc, (compSquare g h).w, Category.assoc, hw _ (Finsupp.mem_support_iff.mp hh)]

-- Retain the integral presentation and change only its map to the target.
private lemma liftSupport (b : Generator U Y) (f : X ⟶ Y) (r : X ⟶ U)
    (u : b.presentation.scheme ⟶ X.scheme.left)
    (hu : u ≫ f.left = dst b) (hr : u ≫ r.left = src b) :
    ∃ g : Generator U X, dst g ≫ r.left = src g ∧
      ∃ v : g.presentation.scheme ⟶ b.presentation.scheme, IsIso v ∧
        src g = v ≫ src b ∧ dst g ≫ f.left = v ≫ dst b := by
  let j := pullback.lift (src b) u (show src b ≫ U.scheme.hom = u ≫ X.scheme.hom by
    rw [← hr, Category.assoc, Over.w])
  let m : productScheme U X ⟶ productScheme U Y :=
    pullback.lift (pullback.fst U.scheme.hom X.scheme.hom)
      (pullback.snd U.scheme.hom X.scheme.hom ≫ f.left) (by
        rw [Category.assoc, Over.w, pullback.condition])
  have hj : j ≫ m = b.presentation.inclusion := by
    apply pullback.hom_ext
    · simp only [j, m, Category.assoc, pullback.lift_fst, src]
    · simp only [j, m, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hu, dst]
  have : IsSeparated (m ≫ pullback.fst U.scheme.hom Y.scheme.hom) := by
    dsimp only [m]; rw [pullback.lift_fst]; infer_instance
  have := IsSeparated.of_comp m (pullback.fst U.scheme.hom Y.scheme.hom)
  have : IsClosedImmersion (j ≫ m) := by rw [hj]; infer_instance
  have := IsClosedImmersion.of_comp j m
  have hjs : j ≫ pullback.fst U.scheme.hom X.scheme.hom = src b := pullback.lift_fst _ _ _
  let s : Closeds (productScheme U X) := ⟨Set.range j, j.isClosedEmbedding.isClosed_range⟩
  let L : SupportPresentation U X s := {
    scheme := b.presentation.scheme
    inclusion := j
    finite := by rw [hjs]; exact b.presentation.finite
    support_eq := rfl
    component := by rw [hjs]; exact b.presentation.component }
  let g : Generator U X := ⟨s, ⟨L⟩⟩
  obtain ⟨e, he⟩ := exists_iso_hom_comp_eq_of_range_eq g.presentation.inclusion j
    g.presentation.support_eq
  have hs : src g = e.hom ≫ src b := by rw [← hjs, ← Category.assoc, he]
  have ht : dst g = e.hom ≫ u := by
    unfold dst
    rw [← he, Category.assoc, show j ≫ pullback.snd _ _ = u from pullback.lift_snd _ _ _]
  exact ⟨g, by rw [ht, Category.assoc, hr, hs], e.hom, inferInstance, hs,
    by rw [ht, Category.assoc, hu]⟩

private def liftCoefficients {S : SmoothScheme k} (p : U ⟶ S) (q : Y ⟶ S)
    (f : X ⟶ Y) (r : X ⟶ U) (sq : IsPullback f.left r.left q.left p.left)
    (D : CompositionSystem k) (G : GraphSystem k) (a : CoefficientCycles U Y R)
    (ha : ∀ b, a b ≠ 0 → src b ≫ p.left = dst b ≫ q.left) :
    {s : {g : Generator U X // dst g ≫ r.left = src g} →₀ R //
      composeCoefficient D R (Finsupp.mapDomain Subtype.val s) (coefficientGraph G R f) = a} := by
  classical
  let lift (b : a.support) :=
    let e := (ha b.val (Finsupp.mem_support_iff.mp b.property)).symm
    liftSupport b.val f r (sq.lift _ _ e) (sq.lift_fst _ _ e) (sq.lift_snd _ _ e)
  let g (b : a.support) : {g : Generator U X // dst g ≫ r.left = src g} :=
    ⟨(lift b).choose, (lift b).choose_spec.1⟩
  refine ⟨∑ b ∈ a.support.attach, Finsupp.single (g b) (a b.val), ?_⟩
  rw [Finsupp.mapDomain_finsetSum, pushSum]
  refine Eq.trans ?_ ((Finset.sum_attach a.support (fun b => Finsupp.single b (a b))).trans
    a.sum_single)
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨v, hv, hs, ht⟩ := (lift b).choose_spec.2
  rw [Finsupp.mapDomain_single]
  exact pushSingle _ _ f v hs ht D G _

open FiniteTransferProductModels MotivicStandardSchemes
open MotivicFinitePermutationModels MotivicPowerQuotientModels

set_option linter.unusedVariables false in
/-- Lift the original descended diagonal cycle to that same actual relative bundle. -/
@[nolint unusedArguments]
public def relativePowerCycle (k H : Type) [Field k] [Group H] [Fintype H]
    [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
    (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
    (X : SmoothScheme k) [IsAffine X.scheme.left] (Q : PowerQuotient P U r X)
    (D : CompositionSystem k) (G : GraphSystem k) (R : Type 1) [CommRing R]
    (A : StandardSchemes P) (i : ℕ) (V : VectorQuotient P U r A i)
    (hV : V.IsNormalized P U r)
    (z : CoefficientCycles X (A.affine i) R) (E : ExternalSystem P)
    (B : CycleDescent P U r Q D G R A i V z E) (d : DiagonalDescent P U r Q)
    (W : PullbackPowerBundle P U r A i V (X := X)) :
    RelativePowerCycle P U r Q D G R A i V z B d W := by
  let a := diagonalCycle P U r Q D G R A i V z B d
  have h : ∀ b, a b ≠ 0 → src b ≫ (P.geometry X U.base).snd.left =
      dst b ≫ V.bundle.projection.left := by
    intro b hb
    rw [← d.baseEquation]
    exact preOver Q.baseMap V.bundle.projection d.map D G B.value B.relative b hb
  let lift := liftCoefficients (P.geometry X U.base).snd V.bundle.projection
    (W.map P U r A i V) W.bundle.projection W.cartesian D G a h
  exact ⟨lift.val, lift.property⟩

end WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

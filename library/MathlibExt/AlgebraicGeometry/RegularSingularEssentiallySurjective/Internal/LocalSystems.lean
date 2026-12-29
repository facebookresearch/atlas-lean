/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import MathlibExt.AlgebraicGeometry.RegularSingularSolutionSheaf
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Localization
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Local constancy of local systems on the punctured line

A finite-rank local system on `ℂ \ S` has bijective germ maps over small balls
(`exists_germ_bijective`) and finite-dimensional stalks (`stalk_finite`). The constant sheaf is the
sheaf of locally constant functions, whose sections over a nonempty preconnected open are constants;
its stalks have the dimension of its value (`finrank_stalk_constantSheaf`).
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open MathlibExt.AlgebraicGeometry.PerverseSheaves

/-! ### The constant sheaf -/

section

variable (Z : TopCat.{0}) (V : ModuleCat.{0} ℂ)

/-- The inclusion of a smaller open into a larger one, as a continuous map. -/
private def openInclusionMap {U W : Opens Z} (h : W ≤ U) : C(W, U) :=
  ⟨fun y => ⟨y.1, h y.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The presheaf of locally constant `V`-valued functions. -/
private def locallyConstantPresheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) Z where
  obj U := ModuleCat.of ℂ (LocallyConstant U.unop V)
  map {U W} i := ModuleCat.ofHom (LocallyConstant.comapₗ ℂ (openInclusionMap Z i.unop.le))
  map_id U := by
    ext f y
    rfl
  map_comp i j := by
    ext f y
    rfl

variable {Z V}

/-- **Sections over a preconnected open.** Evaluation at a point of a preconnected open `W` is a
linear equivalence from the locally constant functions on `W` to `V`. -/
private def evalEquivOfPreconnected (W : Opens Z) (hW : IsPreconnected (W : Set Z)) (x : Z)
    (hx : x ∈ W) : LocallyConstant W V ≃ₗ[ℂ] V where
  toFun f := f ⟨x, hx⟩
  invFun v := LocallyConstant.const W v
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by
    have : PreconnectedSpace W := Subtype.preconnectedSpace hW
    ext y
    exact f.apply_eq_of_preconnectedSpace _ _
  right_inv v := rfl

/-- Compatible locally constant functions on the members of an open cover glue. -/
private theorem exists_glue {ι : Type} (U : ι → Opens Z) (sf : ∀ i, LocallyConstant (U i) V)
    (hcomp : ∀ i j (y : Z) (hi : y ∈ U i) (hj : y ∈ U j), sf i ⟨y, hi⟩ = sf j ⟨y, hj⟩) :
    ∃ s : LocallyConstant ↥(iSup U) V,
      ∀ i (y : Z) (hi : y ∈ U i), s ⟨y, Opens.mem_iSup.2 ⟨i, hi⟩⟩ = sf i ⟨y, hi⟩ := by
  classical
  let idx : ↥(iSup U) → ι := fun z => (Opens.mem_iSup.1 z.2).choose
  have hidx : ∀ z : ↥(iSup U), z.1 ∈ U (idx z) :=
    fun z => (Opens.mem_iSup.1 z.2).choose_spec
  let f : ↥(iSup U) → V := fun z => sf (idx z) ⟨z.1, hidx z⟩
  have hf : ∀ i (z : ↥(iSup U)) (hi : z.1 ∈ U i), f z = sf i ⟨z.1, hi⟩ :=
    fun i z hi => hcomp _ _ _ _ _
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z
    obtain ⟨O, hO, hzO, hconst⟩ :=
      (IsLocallyConstant.iff_exists_open _).1 (sf (idx z)).isLocallyConstant ⟨z.1, hidx z⟩
    refine ⟨Subtype.val ⁻¹' (Subtype.val '' O), ?_, ⟨_, hzO, rfl⟩, ?_⟩
    · exact ((U (idx z)).isOpen.isOpenMap_subtype_val O hO).preimage continuous_subtype_val
    · rintro w ⟨y, hyO, hyw⟩
      have hw : w.1 ∈ U (idx z) := hyw ▸ y.2
      rw [hf (idx z) w hw, hf (idx z) z (hidx z)]
      have : (⟨w.1, hw⟩ : U (idx z)) = y := Subtype.ext hyw.symm
      rw [this]
      exact hconst y hyO
  exact ⟨⟨f, hlc⟩, fun i y hi => hf i ⟨y, _⟩ hi⟩

/-- **The presheaf of locally constant functions is a sheaf.** -/
private theorem locallyConstantPresheaf_isSheaf : (locallyConstantPresheaf Z V).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let sf' : ∀ i, LocallyConstant (U i) V := fun i => sf i
  have hcomp : ∀ i j (y : Z) (hi : y ∈ U i) (hj : y ∈ U j), sf' i ⟨y, hi⟩ = sf' j ⟨y, hj⟩ :=
    fun i j y hi hj => congrArg (fun g : LocallyConstant ↥(U i ⊓ U j) V => g ⟨y, hi, hj⟩)
      (hsf i j)
  obtain ⟨s, hs⟩ := exists_glue U sf' hcomp
  refine ⟨s, fun i => LocallyConstant.ext fun z => hs i z.1 z.2, fun t ht => ?_⟩
  refine LocallyConstant.ext fun z => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 z.2
  exact (congrArg (fun g : LocallyConstant (U i) V => g ⟨z.1, hi⟩) (ht i)).trans (hs i z.1 hi).symm

/-- **Germs of locally constant functions over a preconnected open.** Over a preconnected open `W`,
every germ map of the presheaf of locally constant functions is bijective. -/
private theorem locallyConstant_germ_bijective (W : Opens Z) (hW : IsPreconnected (W : Set Z))
    (x : Z) (hx : x ∈ W) :
    Function.Bijective (ConcreteCategory.hom ((locallyConstantPresheaf Z V).germ W x hx)) := by
  constructor
  · intro s t hst
    obtain ⟨O, hxO, iU, iV, h⟩ := TopCat.Presheaf.germ_eq
      (locallyConstantPresheaf Z V) x hx hx s t hst
    have hx' : (show LocallyConstant W V from s) ⟨x, hx⟩ =
        (show LocallyConstant W V from t) ⟨x, hx⟩ :=
      congrArg (fun g : LocallyConstant O V => g ⟨x, hxO⟩) h
    exact (evalEquivOfPreconnected W hW x hx).injective hx'
  · intro g
    obtain ⟨O, hxO, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (locallyConstantPresheaf Z V) g
    let s' : LocallyConstant O V := s
    obtain ⟨O', hO', hxO', hconst⟩ :=
      (IsLocallyConstant.iff_exists_open _).1 s'.isLocallyConstant ⟨x, hxO⟩
    let N : Opens Z := ⟨Subtype.val '' O', O.isOpen.isOpenMap_subtype_val O' hO'⟩
    have hNO : N ≤ O := by
      rintro y ⟨z, -, rfl⟩
      exact z.2
    let N' : Opens Z := N ⊓ W
    have hxN' : x ∈ N' := ⟨⟨_, hxO', rfl⟩, hx⟩
    let i1 : N' ⟶ W := homOfLE inf_le_right
    let i2 : N' ⟶ O := homOfLE (inf_le_left.trans hNO)
    let c : ToType ((locallyConstantPresheaf Z V).obj (op W)) :=
      (LocallyConstant.const W (s' ⟨x, hxO⟩) : LocallyConstant W V)
    refine ⟨c, ?_⟩
    have e1 := TopCat.Presheaf.germ_res_apply (locallyConstantPresheaf Z V) i1 x hxN' c
    have e2 := TopCat.Presheaf.germ_res_apply (locallyConstantPresheaf Z V) i2 x hxN' s
    rw [← hs]
    refine e1.symm.trans (Eq.trans ?_ e2)
    congr 1
    refine LocallyConstant.ext fun y => ?_
    obtain ⟨z, hzO', hzy⟩ := y.2.1
    change s' ⟨x, hxO⟩ = s' ⟨y.1, hNO y.2.1⟩
    have : (⟨y.1, hNO y.2.1⟩ : O) = z := Subtype.ext hzy.symm
    rw [this]
    exact (hconst z hzO').symm

variable (Z V) in
/-- The sheaf of locally constant `V`-valued functions. -/
private def locallyConstantSheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) Z :=
  ⟨locallyConstantPresheaf Z V, locallyConstantPresheaf_isSheaf⟩

variable (Z V) in
/-- The constant functions, from the constant presheaf to the locally constant functions. -/
private def constToLocallyConstant :
    (Functor.const (Opens Z)ᵒᵖ).obj V ⟶ locallyConstantPresheaf Z V where
  app U := ModuleCat.ofHom (LocallyConstant.constₗ ℂ)
  naturality U W i := by
    ext v
    rfl

variable (Z V) in
/-- Every locally constant function is locally a constant function. -/
private theorem constToLocallyConstant_isLocallySurjective :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology Z) (constToLocallyConstant Z V) := by
  constructor
  intro U s
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  let s' : LocallyConstant U V := s
  obtain ⟨O, hO, hxO, hconst⟩ :=
    (IsLocallyConstant.iff_exists_open _).1 s'.isLocallyConstant ⟨x, hx⟩
  let N : Opens Z := ⟨Subtype.val '' O, U.isOpen.isOpenMap_subtype_val O hO⟩
  have hNU : N ≤ U := by
    rintro y ⟨z, -, rfl⟩
    exact z.2
  refine ⟨N, homOfLE hNU, ⟨s' ⟨x, hx⟩, ?_⟩, ⟨_, hxO, rfl⟩⟩
  refine LocallyConstant.ext fun y => ?_
  obtain ⟨z, hzO, hzy⟩ := y.2
  change s' ⟨x, hx⟩ = s' ⟨y.1, hNU y.2⟩
  have : (⟨y.1, hNU y.2⟩ : U) = z := Subtype.ext hzy.symm
  rw [this]
  exact (hconst z hzO).symm

variable (Z V) in
/-- Constant functions that agree on an open agree near each of its points. -/
private theorem constToLocallyConstant_isLocallyInjective :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology Z) (constToLocallyConstant Z V) := by
  constructor
  intro U v w h
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain rfl : v = w := congrArg (fun g : LocallyConstant U.unop V => g ⟨x, hx⟩) h
  exact ⟨U.unop, 𝟙 _, rfl, hx⟩

variable (Z V) in
/-- **Comparison with the constant sheaf.** Mathlib's constant sheaf with value `V` is
isomorphic to the sheaf of locally constant functions. (The constant functions give a morphism
of presheaves that is locally injective and locally surjective.) -/
private theorem nonempty_constantSheaf_iso :
    Nonempty (((constantSheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℂ)).obj V :
      TopCat.Sheaf (ModuleCat.{0} ℂ) Z) ≅ locallyConstantSheaf Z V) := by
  have := constToLocallyConstant_isLocallyInjective Z V
  have := constToLocallyConstant_isLocallySurjective Z V
  have hW : (Opens.grothendieckTopology Z).W (constToLocallyConstant Z V) :=
    GrothendieckTopology.W_of_isLocallyBijective _ _
  have hiso : IsIso ((presheafToSheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℂ)).map
      (constToLocallyConstant Z V)) := ((Opens.grothendieckTopology Z).W_iff _).1 hW
  exact ⟨asIso ((presheafToSheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℂ)).map
    (constToLocallyConstant Z V)) ≪≫ (sheafificationIso (locallyConstantSheaf Z V)).symm⟩

/-- The stalks of a constant sheaf on a locally connected space have the dimension of its value. -/
theorem finrank_stalk_constantSheaf [LocallyConnectedSpace Z] (x : Z) :
    Module.finrank ℂ ((TopCat.Sheaf.presheaf (C := ModuleCat.{0} ℂ) (X := Z)
      ((constantSheaf (Opens.grothendieckTopology Z) _).obj V)).stalk x) = Module.finrank ℂ V := by
  obtain ⟨χ⟩ := nonempty_constantSheaf_iso Z V
  let W : Opens Z := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hW : IsPreconnected (W : Set Z) := isPreconnected_connectedComponent
  let e := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).mapIso
    ((sheafToPresheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℂ)).mapIso χ)
  exact (e.toLinearEquiv.trans ((LinearEquiv.ofBijective _
    (locallyConstant_germ_bijective W hW x mem_connectedComponent)).symm.trans
      (evalEquivOfPreconnected W hW x mem_connectedComponent))).finrank_eq

/-- Germ maps that are isomorphisms transport along an isomorphism of sheaves. -/
private theorem germ_isIso_of_iso {F G : TopCat.Sheaf (ModuleCat.{0} ℂ) Z} (φ : F ≅ G) (W : Opens Z)
    (x : Z) (hx : x ∈ W) (h : IsIso (G.presheaf.germ W x hx)) : IsIso (F.presheaf.germ W x hx) := by
  let ψ : F.presheaf ≅ G.presheaf := (sheafToPresheaf _ _).mapIso φ
  let σ := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).mapIso ψ
  have e := TopCat.Presheaf.stalkFunctor_map_germ W x hx ψ.hom
  have happ : IsIso (ψ.hom.app (op W)) := (ψ.app (op W)).isIso_hom
  have hσ : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).map ψ.hom) := σ.isIso_hom
  have h1 : IsIso (F.presheaf.germ W x hx ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).map ψ.hom) := by
    rw [e]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ happ h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hσ h1

end

/-! ### Germ maps and restrictions -/

/-- A germ map is an isomorphism when the restrictions to arbitrarily small neighbourhoods of the
point are isomorphisms. -/
private theorem germ_isIso_of_res_isIso {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X)
    (B : Opens X) (y : X) (hy : y ∈ B)
    (h : ∀ W : Opens X, y ∈ W → ∃ (V : Opens X) (_ : V ≤ W) (hVB : V ≤ B), y ∈ V ∧
      IsIso (F.presheaf.map (homOfLE hVB).op)) :
    IsIso (F.presheaf.germ B y hy) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro s t hst
    obtain ⟨W, hyW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq F.presheaf y hy hy s t hst
    obtain ⟨V, hVW, hVB, -, hiso⟩ := h W hyW
    have hc : homOfLE hVB = homOfLE hVW ≫ iU := Subsingleton.elim _ _
    have hc' : homOfLE hVB = homOfLE hVW ≫ iV := Subsingleton.elim _ _
    apply ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1
    conv_lhs => rw [hc]
    conv_rhs => rw [hc']
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, op_comp, Functor.map_comp,
      ConcreteCategory.comp_apply, hW]
  · intro g
    obtain ⟨W, hyW, s, hs⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf g
    obtain ⟨V, hVW, hVB, hyV, hiso⟩ := h W hyW
    obtain ⟨t, ht⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hiso).2
      (ConcreteCategory.hom (F.presheaf.map (homOfLE hVW).op) s)
    refine ⟨t, ?_⟩
    rw [← hs, ← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hVB) y hyV t, ht,
      TopCat.Presheaf.germ_res_apply]

/-- A restriction map is an isomorphism when the germ maps at a common point are. -/
private theorem res_isIso_of_germ_isIso {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X)
    {W W' : Opens X} (h : W' ≤ W) (y : X) (hy : y ∈ W')
    (h1 : IsIso (F.presheaf.germ W y (h hy))) (h2 : IsIso (F.presheaf.germ W' y hy)) :
    IsIso (F.presheaf.map (homOfLE h).op) := by
  have e := TopCat.Presheaf.germ_res F.presheaf (homOfLE h) y hy
  have hc : IsIso (F.presheaf.map (homOfLE h).op ≫ F.presheaf.germ W' y hy) := by
    rw [e]
    exact h1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h2 hc

/-! ### Local systems on the punctured line -/

variable {S : Finset ℂ} {L : TopCat.Sheaf (ModuleCat.{0} ℂ) (puncturedLine S)}

/-- A point of `ℂ \ S` in the image of `A` is in `A` (`Function.Injective.mem_set_image`). -/
theorem mem_of_mem_ambientOpen {A : Opens (puncturedLine S)} {z : puncturedLine S}
    (h : z.1 ∈ ambientOpen S A) : z ∈ A :=
  (Subtype.val_injective.mem_set_image (s := (A : Set (puncturedLine S))) (a := z)).mp h

/-- A property of the nearby points of `ℂ \ S` holds near the point in `ℂ`. -/
theorem eventually_nhds_val {x : puncturedLine S} {p : ℂ → Prop}
    (h : ∀ᶠ y : puncturedLine S in 𝓝 x, p y.1) : ∀ᶠ w in 𝓝 x.1, p w := by
  have hopen : IsOpen {z : ℂ | z ∉ S} := S.finite_toSet.isClosed.isOpen_compl
  have e : map (Subtype.val : {z : ℂ | z ∉ S} → ℂ) (𝓝 x) = 𝓝 x.1 :=
    hopen.isOpenEmbedding_subtypeVal.map_nhds_eq x
  rw [← e, eventually_map]
  exact h

/-- Near each point of `ℂ \ S`, the sections of a finite-rank local system over nonempty
preconnected opens are finite-dimensional, and restrictions between them are isomorphisms. -/
private theorem localSystem_exists_nhd (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (x : puncturedLine S) : ∃ U₀ : Opens (puncturedLine S), x ∈ U₀ ∧ ∀ V ≤ U₀,
      IsPreconnected (V : Set (puncturedLine S)) → (V : Set (puncturedLine S)).Nonempty →
        Module.Finite ℂ (L.presheaf.obj (op V)) ∧ ∀ (V' : Opens (puncturedLine S)) (h : V' ≤ V),
          IsPreconnected (V' : Set (puncturedLine S)) → (V' : Set (puncturedLine S)).Nonempty →
            IsIso (L.presheaf.map (homOfLE h).op) := by
  obtain ⟨U₀, hxU₀, V₀, hV₀, ⟨ψ⟩⟩ := hL x
  let ι := openInclusion (puncturedLine S) U₀
  have hf : Topology.IsOpenEmbedding (ConcreteCategory.hom ι) := U₀.isOpenEmbedding
  let F := (hf.sheafPullback (ModuleCat.{0} ℂ)).obj L
  obtain ⟨χ⟩ := nonempty_constantSheaf_iso (TopCat.of U₀) V₀
  let φ : F ≅ locallyConstantSheaf (TopCat.of U₀) V₀ :=
    ((hf.sheafPullbackIso (ModuleCat.{0} ℂ)).app L).symm ≪≫ ψ ≪≫ χ
  have himg : ∀ A : Opens (puncturedLine S), A ≤ U₀ → Subtype.val ''
      ((Opens.map ι).obj A : Set (TopCat.of U₀)) = (A : Set (puncturedLine S)) := fun A hA => by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hz
      exact ⟨⟨z, hA hz⟩, hz, rfl⟩
  have hobj : ∀ A : Opens (puncturedLine S), A ≤ U₀ → hf.functor.obj ((Opens.map ι).obj A) = A :=
    fun A hA => Opens.ext (himg A hA)
  have hpre : ∀ A : Opens (puncturedLine S), A ≤ U₀ → IsPreconnected (A : Set (puncturedLine S)) →
      IsPreconnected ((Opens.map ι).obj A : Set (TopCat.of U₀)) := fun A hA hAc => by
    have h : IsPreconnected (Subtype.val '' ((Opens.map ι).obj A : Set (TopCat.of U₀))) := by
      rw [himg A hA]
      exact hAc
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.1 h
  have hgerm : ∀ (A : Opens (puncturedLine S)) (hA : A ≤ U₀),
      IsPreconnected (A : Set (puncturedLine S)) → ∀ (z : puncturedLine S) (hz : z ∈ A),
        IsIso (F.presheaf.germ ((Opens.map ι).obj A) (⟨z, hA hz⟩ : U₀) hz) := fun A hA hAc z hz =>
    germ_isIso_of_iso φ _ _ _ ((ConcreteCategory.isIso_iff_bijective _).2
      (locallyConstant_germ_bijective _ (hpre A hA hAc) _ _))
  refine ⟨U₀, hxU₀, fun V hVU hV hne => ⟨?_, fun V' h hV' hne' => ?_⟩⟩
  · obtain ⟨z, hz⟩ := hne
    have : Module.Finite ℂ V₀ := hV₀
    let e1 := ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U₀))
      (ModuleCat.{0} ℂ)).mapIso φ).app (op ((Opens.map ι).obj V))
    have hfin : Module.Finite ℂ (F.presheaf.obj (op ((Opens.map ι).obj V))) :=
      Module.Finite.equiv (e1.toLinearEquiv.trans
        (evalEquivOfPreconnected _ (hpre V hVU hV) (⟨z, hVU hz⟩ : U₀) hz)).symm
    have key : ∀ A : Opens (puncturedLine S), A = V → Module.Finite ℂ (L.presheaf.obj (op A)) →
        Module.Finite ℂ (L.presheaf.obj (op V)) := by
      rintro A rfl h
      exact h
    exact key _ (hobj V hVU) hfin
  · obtain ⟨z, hz⟩ := hne'
    have hWW' : (Opens.map ι).obj V' ≤ (Opens.map ι).obj V := fun u hu => h hu
    have hres : IsIso (F.presheaf.map (homOfLE hWW').op) :=
      res_isIso_of_germ_isIso F hWW' (⟨z, hVU (h hz)⟩ : U₀) hz (hgerm V hVU hV z (h hz))
        (hgerm V' (h.trans hVU) hV' z hz)
    have key : ∀ (A A' : Opens (puncturedLine S)) (hAA : A' ≤ A), A = V → A' = V' →
        IsIso (L.presheaf.map (homOfLE hAA).op) → IsIso (L.presheaf.map (homOfLE h).op) := by
      rintro A A' hAA rfl rfl hiso
      exact hiso
    exact key _ _ (hf.functor.monotone hWW') (hobj V hVU) (hobj V' (h.trans hVU)) hres

/-- The points of `ℂ \ S` in a ball. -/
private def ballOpen (S : Finset ℂ) (c : ℂ) (ε : ℝ) : Opens (puncturedLine S) :=
  ⟨Subtype.val ⁻¹' Metric.ball c ε, Metric.isOpen_ball.preimage continuous_subtype_val⟩

private theorem ballOpen_le {S : Finset ℂ} {c : ℂ} {ε : ℝ} {A : Opens (puncturedLine S)}
    (h : Metric.ball c ε ⊆ ambientOpen S A) : ballOpen S c ε ≤ A :=
  fun _ hz => mem_of_mem_ambientOpen (h hz)

private theorem ambientOpen_ballOpen {S : Finset ℂ} {c : ℂ} {ε : ℝ} {A : Opens (puncturedLine S)}
    (h : Metric.ball c ε ⊆ ambientOpen S A) : ambientOpen S (ballOpen S c ε) = Metric.ball c ε := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hw
    obtain ⟨z, -, rfl⟩ := h hw
    exact ⟨z, hw, rfl⟩

private theorem isPreconnected_ballOpen {S : Finset ℂ} {c : ℂ} {ε : ℝ} {A : Opens (puncturedLine S)}
    (h : Metric.ball c ε ⊆ ambientOpen S A) :
    IsPreconnected (ballOpen S c ε : Set (puncturedLine S)) := by
  have hb : IsPreconnected ((Subtype.val : {z : ℂ | z ∉ S} → ℂ) ''
      (ballOpen S c ε : Set (puncturedLine S))) := by
    have e : (Subtype.val : {z : ℂ | z ∉ S} → ℂ) '' (ballOpen S c ε : Set (puncturedLine S)) =
        Metric.ball c ε :=
      ambientOpen_ballOpen h
    rw [e]
    exact (convex_ball c ε).isPreconnected
  exact (Topology.IsInducing.subtypeVal (t := {z : ℂ | z ∉ S})).isPreconnected_image.1 hb

/-- A finite-rank local system has bijective germ maps over some neighbourhood of each point. -/
theorem exists_germ_bijective (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (x : puncturedLine S) : ∃ B : Opens (puncturedLine S), x ∈ B ∧ ∀ (y : puncturedLine S)
      (hy : y ∈ B), Function.Bijective (ConcreteCategory.hom (L.presheaf.germ B y hy)) := by
  obtain ⟨U₀, hxU₀, hU₀⟩ := localSystem_exists_nhd hL x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_ambientOpen S U₀) x.1 ⟨x, hxU₀, rfl⟩
  refine ⟨ballOpen S x.1 ε, Metric.mem_ball_self hε, fun y hy => ?_⟩
  refine (ConcreteCategory.isIso_iff_bijective _).1
    (germ_isIso_of_res_isIso L _ y hy fun W hyW => ?_)
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.1 (isOpen_ambientOpen S (W ⊓ ballOpen S x.1 ε)) y.1
    ⟨y, ⟨hyW, hy⟩, rfl⟩
  have hVle := ballOpen_le hδball
  refine ⟨ballOpen S y.1 δ, hVle.trans inf_le_left, hVle.trans inf_le_right,
    Metric.mem_ball_self hδ, ?_⟩
  exact (hU₀ _ (ballOpen_le hball) (isPreconnected_ballOpen hball) ⟨y, hy⟩).2 _ _
    (isPreconnected_ballOpen hδball) ⟨y, Metric.mem_ball_self hδ⟩

/-- The stalks of a finite-rank local system are finite-dimensional. -/
theorem stalk_finite (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L) (x : puncturedLine S) :
    Module.Finite ℂ (L.presheaf.stalk x) := by
  obtain ⟨U₀, hxU₀, hU₀⟩ := localSystem_exists_nhd hL x
  obtain ⟨B, hxB, hB⟩ := exists_germ_bijective hL x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_ambientOpen S (U₀ ⊓ B)) x.1
    ⟨x, ⟨hxU₀, hxB⟩, rfl⟩
  have hle := ballOpen_le hball
  have := (hU₀ _ (hle.trans inf_le_left) (isPreconnected_ballOpen hball)
    ⟨x, Metric.mem_ball_self hε⟩).1
  have hx : x ∈ ballOpen S x.1 ε := Metric.mem_ball_self hε
  refine Module.Finite.of_surjective (L.presheaf.germ _ x hx).hom fun g => ?_
  obtain ⟨s, rfl⟩ := (hB x hxB).2 g
  exact ⟨_, TopCat.Presheaf.germ_res_apply L.presheaf (homOfLE (hle.trans inf_le_right)) x hx s⟩

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

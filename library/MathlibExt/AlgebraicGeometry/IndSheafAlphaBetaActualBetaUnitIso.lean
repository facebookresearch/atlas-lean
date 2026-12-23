/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafAlphaBetaModels
import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualOrdinaryIndSource
import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Generator.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.Sheafify

/-!
# The unit of the adjunction between beta and alpha

Let $k$ be a field and $X$ a Hausdorff, locally compact and σ-compact space. Assume that the
inclusion of compactly supported sheaves of $k$-vector spaces on $X$ into all sheaves has a left
Kan extension $\alpha$ to ind-sheaves, and that $\alpha$ has a left adjoint $\beta$. Then
`actual_beta_unit_iso` states that the unit $F \to \alpha \beta F$ is an isomorphism for every
sheaf $F$ of $k$-vector spaces on $X$. The proof does not use σ-compactness, which is part of the
stated setting.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.IndSheafAlphaBetaWanted

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafAlphaBetaModels
open MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

section KanExtension

universe v v₁ u₁ u₂ u₃

/-- Let `L`, with unit `η`, be a pointwise left Kan extension of `F` along a dense functor `y`.
If the presheaves `c ↦ (y c ⟶ R G)` and `c ↦ (F c ⟶ G)` are isomorphic, naturally in `G`, then
`L` is left adjoint to `R`. -/
private def kanAdjunction {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v} D]
    {H : Type u₃} [Category.{v} H] {y : C ⥤ D} [y.IsDense] {F : C ⥤ H} {L : D ⥤ H}
    {η : F ⟶ y ⋙ L} (h : (Functor.LeftExtension.mk L η).IsPointwiseLeftKanExtension)
    {R : H ⥤ D} (e : R ⋙ Presheaf.restrictedYoneda y ≅ Presheaf.restrictedYoneda F) : L ⊣ R :=
  let φ (c : C) (G : H) : (y.obj c ⟶ R.obj G) ≃ (F.obj c ⟶ G) := ((e.app G).app (op c)).toEquiv
  have φ_left {c c' : C} {G : H} (f : c' ⟶ c) (x : y.obj c ⟶ R.obj G) :
      φ c' G (y.map f ≫ x) = F.map f ≫ φ c G x := (e.hom.app G).naturality_apply f.op x
  have φ_right {c : C} {G G' : H} (x : y.obj c ⟶ R.obj G) (g : G ⟶ G') :
      φ c G' (x ≫ R.map g) = φ c G x ≫ g :=
    ConcreteCategory.congr_hom (congr_app (e.hom.naturality g) (op c)) x
  -- Both transposes are determined by their values on the maps `y c ⟶ A`.
  let toR (A : D) (G : H) (f : L.obj A ⟶ G) : A ⟶ R.obj G := (y.denseAt A).desc ⟨R.obj G,
    { app := fun j ↦ (φ j.left G).symm (η.app j.left ≫ L.map j.hom ≫ f)
      naturality := fun i j a ↦ (φ i.left G).injective (by
        simp [φ_left, NatTrans.naturality_assoc, ← L.map_comp_assoc]) }⟩
  let ofR (A : D) (G : H) (g : A ⟶ R.obj G) : L.obj A ⟶ G := (h A).desc ⟨G,
    { app := fun j ↦ φ j.left G (j.hom ≫ g)
      naturality := fun i j a ↦ by simp [← φ_left] }⟩
  have toR_spec {A : D} {G : H} (f : L.obj A ⟶ G) {c : C} (x : y.obj c ⟶ A) :
      φ c G (x ≫ toR A G f) = η.app c ≫ L.map x ≫ f := by
    rw [← Equiv.eq_symm_apply]
    exact (congrArg (· ≫ toR A G f) (Category.id_comp x).symm).trans
      ((y.denseAt A).fac _ (CostructuredArrow.mk x))
  have ofR_spec {A : D} {G : H} (g : A ⟶ R.obj G) {c : C} (x : y.obj c ⟶ A) :
      η.app c ≫ L.map x ≫ ofR A G g = φ c G (x ≫ g) :=
    (Category.assoc _ _ _).symm.trans ((h A).fac _ (CostructuredArrow.mk x))
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A G ↦
        { toFun := toR A G
          invFun := ofR A G
          left_inv := fun f ↦ (h A).hom_ext' fun c x ↦ (ofR_spec _ x).trans (toR_spec f x)
          right_inv := fun g ↦ (y.denseAt A).hom_ext' fun c x ↦ (φ c G).injective (by
            simp [ofR_spec, toR_spec]) }
      homEquiv_naturality_left_symm := fun {A' A G} f g ↦ (h A').hom_ext' fun c x ↦ by
        simpa [ofR_spec] using (ofR_spec g (x ≫ f)).symm
      homEquiv_naturality_right := fun {A G G'} f g ↦ (y.denseAt A).hom_ext' fun c x ↦
        (φ c G').injective (by
          have := φ_right (x ≫ toR A G f) g
          simp only [Category.assoc, toR_spec] at this
          simp [toR_spec, this]) }

/-- Maps from an object `c` of `C` to an ind-object `A` are the elements at `c` of the presheaf
underlying `A`. -/
private def restrictedYonedaIndIso (C : Type u₁) [Category.{v} C] :
    Presheaf.restrictedYoneda (Ind.yoneda (C := C)) ≅ Ind.inclusion C :=
  NatIso.ofComponents (fun A ↦ NatIso.ofComponents (fun c ↦ Equiv.toIso
    ((Ind.inclusion.fullyFaithful (C := C)).homEquiv.trans
      (((Ind.yonedaCompInclusion (C := C)).app c.unop).homFromEquiv.trans yonedaEquiv)))
    (fun {c c'} f ↦ by
      ext x
      have : Ind.yonedaCompInclusion.inv.app c'.unop ≫
          (Ind.inclusion C).map (Ind.yoneda.map f.unop ≫ x) =
          yoneda.map f.unop ≫ Ind.yonedaCompInclusion.inv.app c.unop ≫ (Ind.inclusion C).map x := by
        rw [Functor.map_comp]
        exact (Ind.yonedaCompInclusion.inv.naturality_assoc f.unop _).symm
      exact (congrArg yonedaEquiv this).trans (yonedaEquiv_naturality' _ f).symm))
    (fun f ↦ by ext c x; simp [yonedaEquiv])

/-- Every ind-object is the canonical colimit of the objects of `C` mapping to it. -/
private theorem isDense_indYoneda (C : Type u₁) [Category.{v} C] :
    (Ind.yoneda (C := C)).IsDense :=
  .of_fullyFaithful_restrictedYoneda
    ((Ind.inclusion.fullyFaithful (C := C)).ofIso (restrictedYonedaIndIso C).symm)

end KanExtension

section Sheaves

variable (k : Type) [Field k] (X : TopCat.{0})

/-- The sheaf freely generated by a `k`-module over a relatively compact open set is compactly
supported. -/
private theorem isCompactSupported_freeYoneda (U : Opens X)
    (hU : IsCompact (closure (U : Set X))) (M : ModuleCat.{0} k) :
    IsCompactSupported k X (Sheaf.freeYoneda (Opens.grothendieckTopology X) U M) := by
  refine hU.of_isClosed_subset isClosed_closure
    ((ordinarySupport_subset_iff k X _ isClosed_closure).2 fun x hx ↦ ?_)
  let P := Presheaf.freeYoneda U M
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) P
  refine IsZero.of_iso ?_ (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map
    (toSheafify (Opens.grothendieckTopology X) P))).symm
  refine (IsZero.iff_id_eq_zero (TopCat.Presheaf.stalk P x)).2
    (TopCat.Presheaf.stalk_hom_ext _ fun V hxV ↦ ?_)
  -- Near `x` there is an open set `W` disjoint from `U`, and `P` vanishes on it.
  let W : Opens X := V ⊓ ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxW : x ∈ W := ⟨hxV, hx⟩
  have hW : IsZero (P.obj (op W)) := (IsZero.iff_id_eq_zero _).2
    (Sigma.hom_ext _ _ fun f ↦ (hx (subset_closure (leOfHom f hxW))).elim)
  rw [← TopCat.Presheaf.germ_res P (homOfLE inf_le_left : W ⟶ V) x hxW,
    hW.eq_zero_of_src (TopCat.Presheaf.germ P W x hxW), comp_zero, zero_comp, zero_comp]

/-- For a relatively compact open set `U` and a `k`-module `M`, a compactly supported sheaf
represents the functor sending a sheaf `E` to the linear maps from `M` to `E(U)`. -/
private theorem exists_compactSheaf_representing (U : Opens X)
    (hU : IsCompact (closure (U : Set X))) (M : ModuleCat.{0} k) :
    ∃ (c : CompactSheaf k X) (u : M ⟶ c.obj.presheaf.obj (op U)), ∀ E : OrdinarySheaf k X,
      Function.Bijective fun f : c.obj ⟶ E ↦ u ≫ f.hom.app (op U) := by
  have h {E : OrdinarySheaf k X}
      (f : Sheaf.freeYoneda (Opens.grothendieckTopology X) U M ⟶ E) :
      Sheaf.freeYonedaHomEquiv f = Sheaf.freeYonedaHomEquiv (𝟙 _) ≫ f.hom.app (op U) :=
    (congrArg Sheaf.freeYonedaHomEquiv (Category.id_comp f).symm).trans
      ((congrArg Presheaf.freeYonedaHomEquiv
        ((sheafificationAdjunction _ _).homEquiv_naturality_right (𝟙 _) f)).trans
          (Presheaf.freeYonedaHomEquiv_comp _ _))
  exact ⟨⟨_, isCompactSupported_freeYoneda k X U hU M⟩, Sheaf.freeYonedaHomEquiv (𝟙 _),
    fun E ↦ funext (h (E := E)) ▸ Sheaf.freeYonedaHomEquiv.bijective⟩

/-- The relatively compact open sets of a locally compact Hausdorff space form a basis. -/
private theorem isBasis_relativelyCompact [T2Space X] [LocallyCompactSpace X] :
    Opens.IsBasis (Set.range
      (Subtype.val : {U : Opens X // IsCompact (closure (U : Set X))} → Opens X)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨V, hV, hxV, hVU, hc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton U.isOpen (Set.singleton_subset_iff.2 hx)
  exact ⟨⟨V, hV⟩, ⟨⟨⟨V, hV⟩, hc⟩, rfl⟩, hxV rfl, subset_closure.trans hVU⟩

/-- On a locally compact Hausdorff space, every sheaf of `k`-modules is the canonical colimit of
the compactly supported sheaves mapping to it. -/
private theorem isDense_compactAsOrdinary [T2Space X] [LocallyCompactSpace X] :
    (compactAsOrdinary k X).IsDense := by
  choose c u hu using exists_compactSheaf_representing k X
  have hB := isBasis_relativelyCompact X
  -- `a F U` is the map to `F` corresponding to the identity of `F(U)`; it splits over `U`.
  have ha (F : OrdinarySheaf k X) (U : {U : Opens X // IsCompact (closure (U : Set X))}) :
      ∃ a : (c U.1 U.2 (F.presheaf.obj (op U.1))).obj ⟶ F,
        u U.1 U.2 _ ≫ a.hom.app (op U.1) = 𝟙 _ :=
    (hu U.1 U.2 _ F).surjective _
  choose a ha using ha
  have : (Presheaf.restrictedYoneda (compactAsOrdinary k X)).Faithful := ⟨fun {F G f g} h ↦ by
    refine Sheaf.hom_ext (TopCat.Sheaf.hom_ext _ _ hB fun U ↦ ?_)
    have h' : a F U ≫ f = a F U ≫ g :=
      ConcreteCategory.congr_hom (congr_app h (op (c U.1 U.2 _))) (a F U)
    simpa [reassoc_of% ha] using congrArg (fun f ↦ u U.1 U.2 _ ≫ f.hom.app (op U.1)) h'⟩
  have : (Presheaf.restrictedYoneda (compactAsOrdinary k X)).Full := ⟨fun {F G} φ ↦ by
    obtain ⟨ψ, hψ, ψ_comp⟩ : ∃ ψ : ∀ {d : CompactSheaf k X}, (d.obj ⟶ F) → (d.obj ⟶ G),
        (∀ (d : CompactSheaf k X) (b : d.obj ⟶ F), φ.app (op d) b = ψ b) ∧
        ∀ {d e : CompactSheaf k X} (j : d.obj ⟶ e.obj) (b : e.obj ⟶ F), ψ (j ≫ b) = j ≫ ψ b :=
      ⟨fun {d} b ↦ φ.app (op d) b, fun _ _ ↦ rfl, fun {d e} j b ↦
        φ.naturality_apply (Quiver.Hom.op (ObjectProperty.homMk j : d ⟶ e)) b⟩
    let f (U : {U : Opens X // IsCompact (closure (U : Set X))}) :
        F.presheaf.obj (op U.1) ⟶ G.presheaf.obj (op U.1) :=
      u U.1 U.2 _ ≫ (ψ (a F U)).hom.app (op U.1)
    -- Over `U`, the transformation `ψ` is composition with `f U`.
    have hf (U) {d : CompactSheaf k X} (b : d.obj ⟶ F) :
        b.hom.app (op U.1) ≫ f U = (ψ b).hom.app (op U.1) := by
      let v := u U.1 U.2 (d.obj.presheaf.obj (op U.1))
      obtain ⟨j, hj⟩ := (hu U.1 U.2 _ d.obj).surjective (𝟙 _)
      obtain ⟨j', hj'⟩ := (hu U.1 U.2 (d.obj.presheaf.obj (op U.1)) _).surjective
        (b.hom.app (op U.1) ≫ u U.1 U.2 _)
      have h : j ≫ b = j' ≫ a F U := (hu U.1 U.2 _ F).injective (by
        simp [reassoc_of% hj, reassoc_of% hj', ha])
      calc b.hom.app (op U.1) ≫ f U = v ≫ (j' ≫ ψ (a F U)).hom.app (op U.1) := by
            simp [f, v, reassoc_of% hj']
        _ = v ≫ (j ≫ ψ b).hom.app (op U.1) := by rw [← ψ_comp, ← ψ_comp, h]
        _ = (ψ b).hom.app (op U.1) := by simp [v, reassoc_of% hj]
    -- The maps `f U` glue to a morphism of sheaves.
    let g : (inducedFunctor Subtype.val).op ⋙ F.obj ⟶ (inducedFunctor Subtype.val).op ⋙ G.obj :=
      { app := fun U ↦ f U.unop
        naturality := fun U V i ↦ by
          have h := (ψ (a F U.unop)).hom.naturality i.unop.hom.op
          rw [← hf V.unop (a F U.unop),
            reassoc_of% (a F U.unop).hom.naturality i.unop.hom.op] at h
          have := congrArg (u U.unop.1 U.unop.2 _ ≫ ·) h
          simp only [reassoc_of% ha] at this
          exact this.trans (Category.assoc _ _ _).symm }
    refine ⟨⟨TopCat.Sheaf.restrictHomEquivHom F.obj G hB g⟩, ?_⟩
    ext d b
    refine (Sheaf.hom_ext (TopCat.Sheaf.hom_ext _ _ hB fun U ↦ ?_)).trans (hψ _ b).symm
    exact (congrArg (b.hom.app (op U.1) ≫ ·)
      (TopCat.Sheaf.extend_hom_app F.obj G hB g U)).trans (hf U b)⟩
  have : (compactAsOrdinary k X).Full := inferInstanceAs (IsCompactSupported k X).ι.Full
  exact .of_full_of_faithful_restrictedYoneda

/-- On a locally compact Hausdorff space, which need not be σ-compact, the unit from a sheaf `F` to
`α(β(F))` is an isomorphism. -/
private theorem isIso_betaAlphaAdjunction_unit_app [T2Space X] [LocallyCompactSpace X]
    (A : AlphaSource k X) (B : BetaSource k X A) (F : OrdinarySheaf k X) :
    IsIso ((betaAlphaAdjunction k X A B).unit.app F) := by
  let y : CompactSheaf k X ⥤ IndSheaf k X := Ind.yoneda
  let F₀ := alphaGenerators k X
  have : y.IsDense := isDense_indYoneda _
  have : F₀.IsDense := isDense_compactAsOrdinary k X
  have : HasColimitsOfSize.{0, 0} (OrdinarySheaf k X) := ⟨fun _ _ ↦ inferInstance⟩
  have := indPointwise F₀
  have := A.hasKan
  have : (alpha k X A).IsLeftKanExtension (alphaGeneratorUnit k X A) := by
    dsimp only [alpha, alphaGeneratorUnit]
    infer_instance
  -- The restricted Yoneda functor `ι` is fully faithful and right adjoint to `alpha`.
  let ι := ordinaryToInd k X (actual_ordinary_ind_source k X)
  let e : ι ⋙ Presheaf.restrictedYoneda y ≅ Presheaf.restrictedYoneda F₀ :=
    Functor.isoWhiskerLeft ι (restrictedYonedaIndIso _) ≪≫ ordinaryToIndCompInclusion k X _
  have : (ι ⋙ Presheaf.restrictedYoneda y).Faithful := .of_iso e.symm
  have : (ι ⋙ Presheaf.restrictedYoneda y).Full := .of_iso e.symm
  have : ι.Faithful := .of_comp ι (Presheaf.restrictedYoneda y)
  have : ι.Full := .of_comp_faithful ι (Presheaf.restrictedYoneda y)
  let t : Adjunction.Triple (beta k X A B) (alpha k X A) ι :=
    ⟨betaAlphaAdjunction k X A B, kanAdjunction
      (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ (alphaGeneratorUnit k X A)) e⟩
  have : IsIso t.adj₁.unit := t.isIso_unit_iff_isIso_counit.2 inferInstance
  exact inferInstanceAs (IsIso (t.adj₁.unit.app F))

end Sheaves

variable (k : Type) [Field k] (X : TopCat.{0}) [hHausdorff : T2Space X]
  [hLocallyCompact : LocallyCompactSpace X] [hCountableAtInfinity : SigmaCompactSpace X]

include hHausdorff hLocallyCompact hCountableAtInfinity

/-- **Full faithfulness of $\beta$ from sheaves to ind-sheaves.** Let $k$ be a field and $X$ a
Hausdorff, locally compact, σ-compact space. Let $\alpha$ be the functor from ind-sheaves
(ind-objects of compactly supported sheaves of $k$-vector spaces on $X$) to sheaves of $k$-vector
spaces given by the left Kan extension, along the Ind-Yoneda embedding, of the inclusion of
compactly supported sheaves (assumed to exist), and let $\beta$ be a left adjoint of $\alpha$
(assumed to exist). Then for every sheaf $F$ of $k$-vector spaces on $X$, the unit
$F \to \alpha \beta F$ of the adjunction is an isomorphism (equivalently, $\beta$ is fully
faithful). -/
public theorem actual_beta_unit_iso (A : AlphaSource k X) (B : BetaSource k X A)
    (F : OrdinarySheaf k X) : IsIso ((betaAlphaAdjunction k X A B).unit.app F) := by
  have _ := hCountableAtInfinity -- σ-compactness is part of the stated setting, but not needed.
  exact isIso_betaAlphaAdjunction_unit_app k X A B F

end WantedExt.AlgebraicGeometry.IndSheafAlphaBetaWanted

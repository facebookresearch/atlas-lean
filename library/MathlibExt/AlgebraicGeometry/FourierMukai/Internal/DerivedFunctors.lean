/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FourierMukai.Internal.Projection
public import MathlibExt.AlgebraicGeometry.SphericalTwists.TwistComparison

/-!
# Derived functors on resolutions

The derived pullback along a flat morphism, the derived direct image and the derived tensor product
of module sheaves are computed on complexes with K-injective and cellular resolutions. Let `G₁` and
`G₂` be functors between derived categories that are computed on complexes by functors `M` and `N`,
and `P` a property of objects that is closed under isomorphisms. A natural transformation `M ⟶ N`
that is a quasi-isomorphism at every complex whose class satisfies `P` gives an isomorphism between
the restrictions of `G₁` and `G₂` to the objects that satisfy `P` (`descend`).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite TopologicalSpace
  AlgebraicGeometry HomologicalComplex

universe u

namespace MathlibExt.AlgebraicGeometry.FourierMukai.Internal

open TensorSheaf CellularResolution CellularPullback CellularFlat BifunctorColimits CoherentClosure
  KernelComparison

noncomputable section

attribute [local instance] HasDerivedCategory.standard

section Descent

variable {X Y : Scheme.{u}}

/-- If `P` is closed under isomorphisms and `κ` is a quasi-isomorphism on `P`, `G₁ ≅ G₂` on `P`. -/
def descend {G₁ G₂ : D X ⥤ D Y} (P : ObjectProperty (D X)) [P.IsClosedUnderIsomorphisms]
    {M N : Cochains X ⥤ Cochains Y} (e₁ : QQ X ⋙ G₁ ≅ M ⋙ QQ Y) (e₂ : QQ X ⋙ G₂ ≅ N ⋙ QQ Y)
    (κ : M ⟶ N) (h : ∀ E, P ((QQ X).obj E) → QuasiIso (κ.app E)) : P.ι ⋙ G₁ ≅ P.ι ⋙ G₂ :=
  letI : Localization.Lifting (QQ X) (quasiIso X) (QQ X ⋙ G₁) G₁ := ⟨Iso.refl _⟩
  letI : Localization.Lifting (QQ X) (quasiIso X) (QQ X ⋙ G₂) G₂ := ⟨Iso.refl _⟩
  let τ : QQ X ⋙ G₁ ⟶ QQ X ⋙ G₂ := e₁.hom ≫ Functor.whiskerRight κ (QQ Y) ≫ e₂.inv
  let σ : G₁ ⟶ G₂ := Localization.liftNatTrans (QQ X) (quasiIso X) (QQ X ⋙ G₁) (QQ X ⋙ G₂) G₁ G₂ τ
  haveI : ∀ A, IsIso ((Functor.whiskerLeft P.ι σ).app A) := fun A => by
    obtain ⟨E, ⟨e⟩⟩ : ∃ E, Nonempty ((QQ X).obj E ≅ A.obj) :=
      ⟨_, ⟨(QQ X).objObjPreimageIso A.obj⟩⟩
    have h1 : QuasiIso (κ.app E) := h E (P.prop_of_iso e.symm A.property)
    have h2 : IsIso (τ.app E) := by
      have h3 : IsIso ((QQ Y).map (κ.app E)) := inferInstance
      have h4 : IsIso ((Functor.whiskerRight κ (QQ Y)).app E) := h3
      change IsIso (e₁.hom.app E ≫ (Functor.whiskerRight κ (QQ Y)).app E ≫ e₂.inv.app E)
      infer_instance
    have h3 : σ.app ((QQ X).obj E) = τ.app E := by
      refine (Localization.liftNatTrans_app (QQ X) (quasiIso X) (QQ X ⋙ G₁) (QQ X ⋙ G₂) G₁ G₂ τ
        E).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _)
    have h4 : IsIso (σ.app ((QQ X).obj E)) := by
      rw [h3]
      exact h2
    exact (NatTrans.isIso_app_iff_of_iso σ e).1 h4
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerLeft P.ι σ)
  asIso (Functor.whiskerLeft P.ι σ)

/-- Functors on derived categories computed by isomorphic functors on complexes are isomorphic. -/
def descendIso {G₁ G₂ : D X ⥤ D Y} {M N : Cochains X ⥤ Cochains Y} (e₁ : QQ X ⋙ G₁ ≅ M ⋙ QQ Y)
    (e₂ : QQ X ⋙ G₂ ≅ N ⋙ QQ Y) (κ : M ≅ N) : G₁ ≅ G₂ :=
  letI : Localization.Lifting (QQ X) (quasiIso X) (QQ X ⋙ G₁) G₁ := ⟨Iso.refl _⟩
  letI : Localization.Lifting (QQ X) (quasiIso X) (QQ X ⋙ G₂) G₂ := ⟨Iso.refl _⟩
  Localization.liftNatIso (QQ X) (quasiIso X) (QQ X ⋙ G₁) (QQ X ⋙ G₂) G₁ G₂
    (e₁ ≪≫ Functor.isoWhiskerRight κ (QQ Y) ≪≫ e₂.symm)

end Descent

section Resolutions

variable (X : Scheme.{u})

/-- The functorial K-injective resolution of complexes of module sheaves. -/
abbrev RX : Cochains X ⥤ Cochains X := CochainComplex.kInjectiveResolutionFunctor.{u} X.Modules

/-- The inclusion into the functorial K-injective resolution. -/
abbrev iX : 𝟭 (Cochains X) ⟶ RX X := CochainComplex.kInjectiveResolutionInclusion.{u} X.Modules

/-- The functorial K-injective resolution is the identity on the derived category. -/
def RXIso : QQ X ≅ RX X ⋙ QQ X :=
  NatIso.ofComponents (fun E => asIso ((QQ X).map ((iX X).app E))) fun {E E'} f => by
    refine ((QQ X).map_comp _ _).symm.trans
      (Eq.trans (congrArg (QQ X).map ?_) ((QQ X).map_comp _ _))
    exact (iX X).naturality f

/-- The functorial cellular resolution of complexes of module sheaves. -/
abbrev cX : Cochains X ⥤ Cochains X := res (GG X)

private lemma quasiIso_ρX (E : Cochains X) : QuasiIso ((ρ (GG X)).app E) :=
  quasiIso_ρ (GG X) epi_of_sections E

/-- The functorial cellular resolution is the identity on the derived category. -/
def cXIso : cX X ⋙ QQ X ≅ QQ X :=
  NatIso.ofComponents (fun E => haveI := quasiIso_ρX X E; asIso ((QQ X).map ((ρ (GG X)).app E)))
    fun {E E'} f => by
      refine ((QQ X).map_comp _ _).symm.trans
        (Eq.trans (congrArg (QQ X).map ?_) ((QQ X).map_comp _ _))
      exact (ρ (GG X)).naturality f

variable {X}

/-- The cohomology of the class of a complex in the derived category. -/
private def homologyQIso (E : Cochains X) (n : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules n).obj ((QQ X).obj E) ≅ E.homology n :=
  (DerivedCategory.homologyFunctorFactors X.Modules n).app E

private lemma isQuasicoherent_of_iso {F G : X.Modules} (e : F ≅ G)
    (h : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) G :=
  (isQuasicoherent_iff G).2 fun U hU => (tilde.functor _).essImage.prop_of_iso
    ((Scheme.Modules.restrictFunctor hU.fromSpec).mapIso e) ((isQuasicoherent_iff F).1 h U hU)

/-- A complex has quasi-coherent cohomology if and only if its class in the derived category has. -/
lemma quasicoherent_Q_iff (E : Cochains X) : quasicoherent X ((QQ X).obj E) ↔ QCoh E :=
  ⟨fun h n => isQuasicoherent_of_iso (homologyQIso E n) (h n),
    fun h n => isQuasicoherent_of_iso (homologyQIso E n).symm (h n)⟩

/-- Objects with quasi-coherent cohomology are closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsQuasicoherent :
    (quasicoherent X).IsClosedUnderIsomorphisms where
  of_iso e h n := isQuasicoherent_of_iso ((DerivedCategory.homologyFunctor X.Modules n).mapIso e)
    (h n)

private lemma qcoh_of_quasiIso {E E' : Cochains X} (f : E ⟶ E') [QuasiIso f] :
    QCoh E ↔ QCoh E' := by
  rw [← quasicoherent_Q_iff, ← quasicoherent_Q_iff]
  exact (quasicoherent X).prop_iff_of_iso (asIso ((QQ X).map f))

/-- K-injective resolutions preserve quasi-coherent cohomology. -/
lemma qcoh_RX {E : Cochains X} (hE : QCoh E) : QCoh ((RX X).obj E) :=
  (qcoh_of_quasiIso ((iX X).app E)).1 hE

end Resolutions

variable {X Y : Scheme.{u}} {S : Type*} [Category* S]

section Pullback

variable [HasDerivedPullbacks.{u}] (f : X ⟶ Y) [Flat f]

private lemma isIso_pullbackCounit_of_flat : IsIso (derivedPullbackCounit f) :=
  Functor.isIso_of_isLeftDerivedFunctor_of_inverts (W := quasiIso Y) (derivedPullback f)
    (derivedPullbackCounit f) fun K L g hg => by
      have h1 : QuasiIso g := hg
      have h2 : QuasiIso ((PC f).map g) := inferInstance
      exact inferInstanceAs (IsIso ((QQ X).map ((PC f).map g)))

/-- The derived pullback along a flat morphism is computed by the pullback of complexes. -/
def pullD : QQ Y ⋙ derivedPullback f ≅ PC f ⋙ QQ X :=
  @asIso _ _ _ _ (derivedPullbackCounit f) (isIso_pullbackCounit_of_flat f)

end Pullback

section Pushforward

variable [HasDerivedPushforwards.{u}] (f : X ⟶ Y)

/-- The derived direct image of K-injective complexes is computed by the direct image. -/
def pushD (A : S ⥤ Cochains X) (hA : ∀ s, (A.obj s).IsKInjective) :
    A ⋙ QQ X ⋙ derivedPushforward f ≅ A ⋙ pushC f ⋙ QQ Y :=
  haveI : ∀ s, IsIso ((Functor.whiskerLeft A (derivedPushforwardUnit f)).app s) := fun s => by
    have := hA s
    have h1 : (derivedPushforward f).IsRightDerivedFunctor
        (show (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ derivedPushforward f from
            derivedPushforwardUnit f) (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
      derivedPushforward_isRightDerivedFunctor f
    exact RightDerivedKInjective.isIso_unit (Scheme.Modules.pushforward f)
      (derivedPushforwardUnit f) (A.obj s)
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerLeft A (derivedPushforwardUnit f))
  (asIso (Functor.whiskerLeft A (derivedPushforwardUnit f))).symm

end Pushforward

section Tensor

variable [HasDerivedTensors.{u}]

/-- **Derived tensor products with a cellular second factor.** -/
private theorem isIso_counit_of_cell_right (E : Cochains X) {L : Cochains X} (hL : Cell (GG X) L) :
    IsIso ((derivedTensorCounit X).app (E, L)) := by
  let r : (cX X).obj E ⟶ E := (ρ (GG X)).app E
  have hr : QuasiIso r := quasiIso_ρX X E
  let φ : ((cX X).obj E, L) ⟶ (E, L) := (r, 𝟙 L)
  have h1 : IsIso ((derivedTensorCounit X).app ((cX X).obj E, L)) :=
    isIso_counit_of_cell X (cell_res (GG X) E) L
  have h2 : IsIso ((tensorSource X).map φ) :=
    isIso_tensorSource_map X r (𝟙 L) (quasiIso_of_cell_right (tB X) hL r)
  have h3 : IsIso (((QQ X).prod (QQ X)).map φ) := by
    have h4 : IsIso ((QQ X).map r) := inferInstance
    have h5 : IsIso ((QQ X).map (𝟙 L)) := inferInstance
    exact ⟨(inv ((QQ X).map r), inv ((QQ X).map (𝟙 L))),
      Prod.ext (IsIso.hom_inv_id ((QQ X).map r)) (IsIso.hom_inv_id ((QQ X).map (𝟙 L))),
      Prod.ext (IsIso.inv_hom_id ((QQ X).map r)) (IsIso.inv_hom_id ((QQ X).map (𝟙 L)))⟩
  have h4 := (derivedTensorCounit X).naturality φ
  have h5 : IsIso ((((QQ X).prod (QQ X)) ⋙ derivedTensorUncurried X).map φ) :=
    inferInstanceAs (IsIso ((derivedTensorUncurried X).map (((QQ X).prod (QQ X)).map φ)))
  have h6 : IsIso ((((QQ X).prod (QQ X)) ⋙ derivedTensorUncurried X).map φ ≫
      (derivedTensorCounit X).app (E, L)) := by
    rw [h4]
    infer_instance
  exact IsIso.of_isIso_comp_left ((((QQ X).prod (QQ X)) ⋙ derivedTensorUncurried X).map φ) _

/-- The total tensor product with a fixed second factor, for the sheafified tensor product. -/
private def tBT (L : Cochains X) : T₁ (tB X) L ≅ T₁ (curriedTensor X.Modules) L :=
  NatIso.ofComponents (fun K => tIso (tBIso X) K L) fun f => tIso_naturality (tBIso X) f (𝟙 L)

/-- The comparison of the derived and the total tensor products with a fixed second factor. -/
private def tensC (L : Cochains X) : QQ X ⋙ tensorRightDerived X ((QQ X).obj L) ⟶
    T₁ (curriedTensor X.Modules) L ⋙ QQ X :=
  (sectIso (QQ X) (QQ X) (derivedTensorUncurried X) L).hom ≫
    Functor.whiskerLeft (Prod.sectL (Cochains X) L) (derivedTensorCounit X) ≫
      Functor.whiskerRight (cmpSNat X L).hom (QQ X) ≫ Functor.whiskerRight (tBT L).hom (QQ X)

private lemma isIso_tensC_app (E L : Cochains X) (h : IsIso ((derivedTensorCounit X).app (E, L))) :
    IsIso ((tensC L).app E) := by
  change IsIso ((sectIso (QQ X) (QQ X) (derivedTensorUncurried X) L).hom.app E ≫
    (derivedTensorCounit X).app (E, L) ≫ (QQ X).map ((cmpSNat X L).hom.app E) ≫
      (QQ X).map ((tBT L).hom.app E))
  have h1 : IsIso ((cmpSNat X L).hom.app E) := inferInstance
  have h2 : IsIso ((tBT L).hom.app E) := inferInstance
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h
    (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ (QQ X) _ h1)
      (@Functor.map_isIso _ _ _ _ _ _ (QQ X) _ h2)))

/-- The derived tensor product of cellular complexes with `L` is the total tensor product. -/
def tensD₁ (A : S ⥤ Cochains X) (hA : ∀ s, Cell (GG X) (A.obj s)) (L : Cochains X) :
    A ⋙ QQ X ⋙ tensorRightDerived X ((QQ X).obj L) ≅
      A ⋙ T₁ (curriedTensor X.Modules) L ⋙ QQ X :=
  haveI : ∀ s, IsIso ((Functor.whiskerLeft A (tensC L)).app s) := fun s =>
    isIso_tensC_app _ _ (isIso_counit_of_cell X (hA s) L)
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerLeft A (tensC L))
  asIso (Functor.whiskerLeft A (tensC L))

/-- The derived tensor product with a cellular complex `L` is the total tensor product. -/
def tensD₂ {L : Cochains X} (hL : Cell (GG X) L) :
    QQ X ⋙ tensorRightDerived X ((QQ X).obj L) ≅ T₁ (curriedTensor X.Modules) L ⋙ QQ X :=
  haveI : ∀ E, IsIso ((tensC L).app E) := fun E =>
    isIso_tensC_app _ _ (isIso_counit_of_cell_right E hL)
  haveI := NatIso.isIso_of_isIso_app (tensC L)
  asIso (tensC L)

/-- The symmetry of total tensor products, with a fixed factor. -/
def braidT (L : Cochains X) :
    T₁ (curriedTensor X.Modules) L ≅ T₂ (curriedTensor X.Modules) L :=
  NatIso.ofComponents (fun K => tIso (BraidedCategory.curriedBraidingNatIso X.Modules) K L ≪≫
    mapBifunctorFlipIso L K (curriedTensor X.Modules) (ComplexShape.up ℤ)) fun {K K'} f => by
      have h1 := tIso_naturality (BraidedCategory.curriedBraidingNatIso X.Modules) f (𝟙 L)
      have h2 := mapBifunctorFlipIso_hom_naturality (𝟙 L) f (curriedTensor X.Modules)
        (ComplexShape.up ℤ)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans ?_)
      exact (Category.assoc _ _ _).symm

end Tensor

end

end MathlibExt.AlgebraicGeometry.FourierMukai.Internal

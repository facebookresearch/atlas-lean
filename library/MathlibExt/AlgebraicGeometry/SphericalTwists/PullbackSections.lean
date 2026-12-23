/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.AffineVanishing
public import MathlibExt.AlgebraicGeometry.AffineCoefficientModules

/-!
# Sections of the pullback of a quasi-coherent module over affine opens

Sections of the pullback of a quasi-coherent module sheaf over affine open subsets, in terms of a
basis of functions (`pull_bijective`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry TensorProduct

universe u

namespace MathlibExt.AlgebraicGeometry.PullbackSections

open AffineCoefficientModules AffineVanishing

noncomputable section

section Affine

variable {A C : CommRingCat.{u}} (g : A ⟶ C)

-- The pulled back section.
def pullTop (G : (Spec A).Modules) (m : Γ(G, ⊤)) :
    Γ((Scheme.Modules.pullback (Spec.map g)).obj G, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map g)).unit.app G).app ⊤ m

-- Sections of the pullback of a quasi-coherent module along a map of affine schemes.
lemma exists_top (G : (Spec A).Modules) (hG : qc A G) :
    ∃ (M : ModuleCat.{u} A) (e : Γ(G, ⊤) ≃ₗ[A] M)
      (e' : Γ((Scheme.Modules.pullback (Spec.map g)).obj G, ⊤) ≃ₗ[C]
        (ModuleCat.extendScalars g.hom).obj M),
      ∀ m, e' (pullTop g G m) =
        (ModuleCat.extendRestrictScalarsAdj g.hom).unit.app M (e m) := by
  obtain ⟨M, ⟨a⟩⟩ := hG
  let P := Scheme.Modules.pullback (Spec.map g)
  let u := (tilde.toTildeΓNatIso (R := A)).app M
  let N := (ModuleCat.extendScalars g.hom).obj M
  let u' := (tilde.toTildeΓNatIso (R := C)).app N
  let i : moduleSpecΓFunctor.obj G ≅ M := moduleSpecΓFunctor.mapIso a.symm ≪≫ u.symm
  let i' : moduleSpecΓFunctor.obj (P.obj G) ≅ N :=
    moduleSpecΓFunctor.mapIso (P.mapIso a.symm ≪≫ (pullbackTildeIso g).app M) ≪≫ u'.symm
  refine ⟨M, i.toLinearEquiv, i'.toLinearEquiv, fun m => ?_⟩
  obtain ⟨x, rfl⟩ := i.symm.toLinearEquiv.surjective m
  have h1 : i.toLinearEquiv (i.symm.toLinearEquiv x) = x := by
    change (i.inv ≫ i.hom) x = x
    rw [i.inv_hom_id]
    rfl
  refine Eq.trans ?_ (congrArg ((ModuleCat.extendRestrictScalarsAdj g.hom).unit.app M) h1).symm
  have h2 := congr($(pullbackTildeIso_unit g M) x)
  have h3 : pullTop g G (i.symm.toLinearEquiv x) =
      (P.map a.hom).app ⊤ (pullTop g ((tilde.functor A).obj M) (u.hom x)) := by
    have := (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map g)).unit.naturality a.hom
    exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c ⊤) this) (u.hom x))
  refine (congrArg i'.toLinearEquiv h3).trans ?_
  have h4 : ∀ z, i'.toLinearEquiv ((P.map a.hom).app ⊤ z) =
      u'.inv (((pullbackTildeIso g).hom.app M).app ⊤ z) := by
    intro z
    have h5 : P.map a.hom ≫ P.map a.inv = 𝟙 _ := by rw [← P.map_comp, a.hom_inv_id, P.map_id]
    have h6 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c ⊤) h5) z)
    exact congrArg (fun w => u'.inv (((pullbackTildeIso g).hom.app M).app ⊤ w)) h6
  refine (h4 _).trans ?_
  have h7 : ((pullbackTildeIso g).hom.app M).app ⊤ (pullTop g ((tilde.functor A).obj M) (u.hom x)) =
      u'.hom ((ModuleCat.extendRestrictScalarsAdj g.hom).unit.app M x) := h2
  refine (congrArg u'.inv h7).trans ?_
  exact congr($(u'.hom_inv_id) _)

-- Sections of the pullback in terms of a basis of the target ring.
lemma top_bijective {B : Type*} (c : B → C)
    (hc : letI := g.hom.toAlgebra; ∃ b : Module.Basis B A C, ⇑b = c)
    (G : (Spec A).Modules) (hG : qc A G) :
    Function.Bijective (fun m : B →₀ Γ(G, ⊤) => m.sum fun b x => c b • pullTop g G x) := by
  classical
  let _ := g.hom.toAlgebra
  obtain ⟨b, rfl⟩ := hc
  obtain ⟨M, e, e', h⟩ := exists_top g G hG
  let ε : (B →₀ Γ(G, ⊤)) ≃ (B →₀ M) := Finsupp.mapRange.equiv e.toEquiv (map_zero e)
  let t : TensorProduct A C M ≃ₗ[A] (B →₀ M) := TensorProduct.equivFinsuppOfBasisLeft b
  have h1 : (fun m : B →₀ Γ(G, ⊤) => e' (m.sum fun i x => b i • pullTop g G x)) =
      fun m => (show (ModuleCat.extendScalars g.hom).obj M from t.symm (ε m)) := by
    funext m
    have h3 : t.symm (ε m) = (ε m).sum fun i n => b i ⊗ₜ[A] n :=
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply _ _
    refine Eq.trans ?_ h3.symm
    rw [Finsupp.sum, map_sum]
    refine Eq.trans ?_ (Finsupp.sum_mapRange_index (f := e) (hf := map_zero e) (g := m)
      (h := fun i (n : M) => b i ⊗ₜ[A] n) (fun i => TensorProduct.tmul_zero _ _)).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h]
    refine (ModuleCat.ExtendScalars.smul_tmul g.hom (b i) (1 : C) (e (m i))).trans ?_
    rw [mul_one]
  have h2 : Function.Bijective (fun m : B →₀ Γ(G, ⊤) =>
      e' (m.sum fun i x => b i • pullTop g G x)) := by
    rw [h1]
    exact t.symm.bijective.comp ε.bijective
  exact (Function.Bijective.of_comp_iff' e'.bijective _).1 h2

end Affine

section Global

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- **Pullback of sections.** For a morphism of schemes `f : Y ⟶ X`, open subsets `U` of `X` and `V`
of `Y` with `V ≤ f⁻¹(U)`, and a module sheaf `F` on `X`, the additive map from the sections of `F`
over `U` to the sections of `f^* F` over `V`. -/
def pull {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) (F : X.Modules) :
    Γ(F, U) →+ Γ((Scheme.Modules.pullback f).obj F, V) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U ≫
    ((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE h).op).hom

lemma pull_smul {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) (F : X.Modules) (r : Γ(X, U))
    (m : Γ(F, U)) : pull f h F (r • m) = f.appLE U V h r • pull f h F m := by
  have h1 := Scheme.Modules.Hom.app_smul
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F) r m
  refine (congrArg (((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE h).op) h1).trans ?_
  refine (Scheme.Modules.map_smul ((Scheme.Modules.pullback f).obj F) (homOfLE h) (f.app U r)
    _).trans ?_
  rfl

variable {A C : CommRingCat.{u}} (g : A ⟶ C) (jU : Spec A ⟶ X) [IsOpenImmersion jU]
  (jW : Spec C ⟶ Y) [IsOpenImmersion jW] (comm : Spec.map g ≫ jU = jW ≫ f)

-- The comparison of right adjoints.
def rightIso : Scheme.Modules.pushforward (Spec.map g) ⋙ Scheme.Modules.pushforward jU ≅
    Scheme.Modules.pushforward jW ⋙ Scheme.Modules.pushforward f :=
  Scheme.Modules.pushforwardComp _ _ ≪≫ Scheme.Modules.pushforwardCongr comm ≪≫
    (Scheme.Modules.pushforwardComp _ _).symm

lemma unit_ofNatIsoRight {C₁ D₁ : Type*} [Category* C₁] [Category* D₁] {F : C₁ ⥤ D₁}
    {G H : D₁ ⥤ C₁} (adj : F ⊣ G) (iso : G ≅ H) (Z : C₁) :
    (adj.ofNatIsoRight iso).unit.app Z = adj.unit.app Z ≫ iso.hom.app (F.obj Z) := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]

-- The restriction of a pullback is the pullback of the restriction.
def restrictPullbackIso :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor jW ≅
      Scheme.Modules.restrictFunctor jU ⋙ Scheme.Modules.pullback (Spec.map g) :=
  Adjunction.leftAdjointUniq
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (Scheme.Modules.restrictAdjunction jW))
    (((Scheme.Modules.restrictAdjunction jU).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map g))).ofNatIsoRight
        (rightIso f g jU jW comm))

lemma restrictPullbackIso_pull (F : X.Modules) (h : jW ''ᵁ ⊤ ≤ f ⁻¹ᵁ (jU ''ᵁ ⊤))
    (m : Γ(F, jU ''ᵁ ⊤)) :
    ((restrictPullbackIso f g jU jW comm).hom.app F).app ⊤ (pull f h F m) =
      pullTop g ((Scheme.Modules.restrictFunctor jU).obj F) m := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (Scheme.Modules.restrictAdjunction jW))
    (((Scheme.Modules.restrictAdjunction jU).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map g))).ofNatIsoRight
        (rightIso f g jU jW comm)) F
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c (jU ''ᵁ ⊤)) h1) m)
  let κ := (restrictPullbackIso f g jU jW comm).hom.app F
  let P := (Scheme.Modules.pullback (Spec.map g)).obj ((Scheme.Modules.restrictFunctor jU).obj F)
  let O1 : (Spec C).Opens := jW ⁻¹ᵁ (f ⁻¹ᵁ (jU ''ᵁ ⊤))
  have hO1 : (⊤ : (Spec C).Opens) ≤ O1 := fun z _ => h ⟨z, trivial, rfl⟩
  have hO2 : (⊤ : (Spec A).Opens) ≤ jU ⁻¹ᵁ (jU ''ᵁ ⊤) := fun z _ => ⟨z, trivial, rfl⟩
  have hO3 : O1 = Spec.map g ⁻¹ᵁ (jU ⁻¹ᵁ (jU ''ᵁ ⊤)) := by
    have h4 : (jW ≫ f) ⁻¹ᵁ (jU ''ᵁ ⊤) = (Spec.map g ≫ jU) ⁻¹ᵁ (jU ''ᵁ ⊤) := by rw [comm]
    exact h4
  let m' : Γ((Scheme.Modules.restrictFunctor jU).obj F, jU ⁻¹ᵁ (jU ''ᵁ ⊤)) :=
    F.presheaf.map (homOfLE (jU.image_preimage_le (jU ''ᵁ ⊤))).op m
  let n := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app (jU ''ᵁ ⊤) m
  let G := (Scheme.Modules.pullback f).obj F
  let e := ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map g)).unit.app
          ((Scheme.Modules.restrictFunctor jU).obj F))
  have h3 : κ.app O1 (G.presheaf.map (homOfLE (jW.image_preimage_le (f ⁻¹ᵁ (jU ''ᵁ ⊤)))).op n) =
      P.presheaf.map (eqToHom hO3).op (e.app (jU ⁻¹ᵁ (jU ''ᵁ ⊤)) m') := by
    refine Eq.trans ?_ (h2.trans ?_)
    · rfl
    · rw [unit_ofNatIsoRight]
      rfl
  have h5 := congr($(κ.mapPresheaf.naturality (homOfLE hO1).op)
    (G.presheaf.map (homOfLE (jW.image_preimage_le (f ⁻¹ᵁ (jU ''ᵁ ⊤)))).op n))
  have h6 := congr($(e.mapPresheaf.naturality (homOfLE hO2).op) m')
  have h7 : pull f h F m = ((Scheme.Modules.restrictFunctor jW).obj G).presheaf.map
      (homOfLE hO1).op
        (G.presheaf.map (homOfLE (jW.image_preimage_le (f ⁻¹ᵁ (jU ''ᵁ ⊤)))).op n) := by
    refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _)
    refine Eq.trans ?_ (congr($(G.presheaf.map_comp _ _) n))
    rfl
  have h8 : ((Scheme.Modules.restrictFunctor jU).obj F).presheaf.map (homOfLE hO2).op m' = m := by
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
    refine (congr($(F.presheaf.map_comp _ _) m)).symm.trans ?_
    exact congr($(F.presheaf.map_id _) m)
  refine (congrArg (κ.app ⊤) h7).trans ?_
  refine h5.trans ?_
  refine (congrArg (P.presheaf.map (homOfLE hO1).op) h3).trans ?_
  refine Eq.trans ?_ (congrArg (e.app ⊤) h8)
  refine Eq.trans ?_ h6.symm
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  exact (congr($(P.presheaf.map_comp _ _) _)).symm

include comm in
-- Sections of the pullback of a quasi-coherent module over a pair of affine opens.
lemma pull_bijective_aux {B : Type*} (c : B → C)
    (hc : letI := g.hom.toAlgebra; ∃ b : Module.Basis B A C, ⇑b = c)
    (F : X.Modules) (hF : qc A ((Scheme.Modules.restrictFunctor jU).obj F))
    {U : X.Opens} {W : Y.Opens} (hU : jU ''ᵁ ⊤ = U) (hW : jW ''ᵁ ⊤ = W) (h : W ≤ f ⁻¹ᵁ U)
    (r : B → Γ(Y, W)) (hr : ∀ b, r b = Y.presheaf.map (eqToHom hW.symm).op
      ((jW.appIso ⊤).inv ((Scheme.ΓSpecIso C).inv (c b)))) :
    Function.Bijective (fun m : B →₀ Γ(F, U) => m.sum fun b x => r b • pull f h F x) := by
  subst hU hW
  have h1 := top_bijective g c hc _ hF
  let κ := (restrictPullbackIso f g jU jW comm).hom.app F
  have hκ : Function.Bijective (κ.app ⊤) := by
    have : IsIso (κ.app ⊤) := by
      have : IsIso κ := inferInstance
      exact inferInstance
    exact ConcreteCategory.bijective_of_isIso (κ.app ⊤)
  refine (Function.Bijective.of_comp_iff' hκ _).1 ?_
  have h3 : ∀ (b : B) (x : Γ(F, jU ''ᵁ ⊤)), κ.app ⊤ (r b • pull f h F x) =
      c b • pullTop g ((Scheme.Modules.restrictFunctor jU).obj F) x := by
    intro b x
    have h2 : r b = (jW.appIso ⊤).inv ((Scheme.ΓSpecIso C).inv (c b)) := by
      rw [hr b]
      exact congr($(Y.presheaf.map_id _) _)
    refine (congrArg (fun a : Γ(Y, jW ''ᵁ ⊤) => κ.app ⊤ (a • pull f h F x)) h2).trans ?_
    refine (Scheme.Modules.Hom.app_smul κ (U := ⊤) ((Scheme.ΓSpecIso C).inv (c b))
      (pull f h F x)).trans ?_
    refine (congrArg (fun y => ((Scheme.ΓSpecIso C).inv (c b)) • y)
      (restrictPullbackIso_pull f g jU jW comm F h x)).trans ?_
    refine (congrArg (fun a : Γ(Spec C, ⊤) =>
      a • pullTop g ((Scheme.Modules.restrictFunctor jU).obj F) x) ?_).trans
        (Scheme.Modules.smul_Spec_def (c b) _).symm
    exact (congr($((Spec C).presheaf.map_id _) _)).symm
  have h4 : (fun m : B →₀ Γ(F, jU ''ᵁ ⊤) => κ.app ⊤ (m.sum fun b x => r b • pull f h F x)) =
      fun m : B →₀ Γ((Scheme.Modules.restrictFunctor jU).obj F, ⊤) =>
        m.sum fun b x => c b • pullTop g ((Scheme.Modules.restrictFunctor jU).obj F) x := by
    funext m
    refine (map_sum (κ.app ⊤).hom _ _).trans ?_
    exact Finset.sum_congr rfl fun b _ => h3 b (m b)
  change Function.Bijective
    (fun m : B →₀ Γ(F, jU ''ᵁ ⊤) => κ.app ⊤ (m.sum fun b x => r b • pull f h F x))
  rw [h4]
  exact h1

lemma fromSpec_section {U : X.Opens} (hU : IsAffineOpen U) (e : U = hU.fromSpec ''ᵁ ⊤)
    (s : Γ(X, U)) : s = X.presheaf.map (eqToHom e).op
      ((hU.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv s)) := by
  have h1 : (hU.fromSpec.appIso ⊤).hom (X.presheaf.map (eqToHom e.symm).op s) =
      (Scheme.ΓSpecIso Γ(X, U)).inv s := by
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE,
      Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    rw [Subsingleton.elim (_ ≫ _) (𝟙 (op (⊤ : (Spec Γ(X, U)).Opens))),
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← h1, ← ConcreteCategory.comp_apply (hU.fromSpec.appIso ⊤).hom, Iso.hom_inv_id]
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _)
  refine Eq.trans ?_ (congr($(X.presheaf.map_comp _ _) s))
  exact (congr($(X.presheaf.map_id _) s)).symm

/-- **Sections of a pullback over affine open subsets.** Let `f : Y ⟶ X` be a morphism of schemes,
`U` and `W` affine open subsets of `X` and `Y` with `W ≤ f⁻¹(U)`, and `F` a quasi-coherent module
sheaf on `X`. If the functions `r b` form a basis of `Γ(Y, W)` over `Γ(X, U)`, then every section of
`f^* F` over `W` is `∑ b, r b • f^*(m b)` for a unique finitely supported family of sections `m b`
of `F` over `U`. -/
theorem pull_bijective {U : X.Opens} {W : Y.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (h : W ≤ f ⁻¹ᵁ U) {B : Type*} (r : B → Γ(Y, W))
    (hr : letI := (f.appLE U W h).hom.toAlgebra; ∃ b : Module.Basis B Γ(X, U) Γ(Y, W), ⇑b = r)
    (F : X.Modules) (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F) :
    Function.Bijective (fun m : B →₀ Γ(F, U) => m.sum fun b x => r b • pull f h F x) := by
  refine pull_bijective_aux f (f.appLE U W h) hU.fromSpec hW.fromSpec
    (IsAffineOpen.SpecMap_appLE_fromSpec f hU hW h) r hr F ?_
    (by rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec])
    (by rw [Scheme.Hom.image_top_eq_opensRange, hW.opensRange_fromSpec]) h r
    (fun b => fromSpec_section hW _ (r b))
  exact (qc_iff _).2 (Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec F)

end Global

end

end MathlibExt.AlgebraicGeometry.PullbackSections

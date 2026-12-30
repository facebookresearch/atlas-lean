/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExtFamilyComparison
public import MathlibExt.AlgebraicGeometry.SphericalTwists.PullbackSections

/-!
# Flat base change for the cohomology of quasi-coherent modules

The cohomology of a quasi-coherent module sheaf over a finite union of affine open subsets
determines the cohomology of its pullback along a flat morphism, in terms of a basis of functions
(`good_iSup`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.FlatBaseChange

open PullbackStalk FlasqueModules SectionExt AffineVanishing PullbackSections ExtComparison Abelian

noncomputable section

section MayerVietoris

variable {X : Scheme.{u}}

instance mono_resZ {V U : X.Opens} (i : V ≤ U) : Mono (resZ i) := by
  rw [Preadditive.mono_iff_isZero_kernel, IsZero.iff_id_eq_zero]
  let ι := Injective.ι (kernel (resZ i))
  let e : Zf V ⟶ Injective.under (kernel (resZ i)) :=
    Injective.factorThru ι (kernel.ι (resZ i))
  have he : kernel.ι (resZ i) ≫ e = ι := Injective.comp_factorThru _ _
  obtain ⟨s, hs⟩ := flq_of_injective (Injective.under (kernel (resZ i))) i (secEquiv V _ e)
  have h1 : resZ i ≫ (secEquiv U _).symm s = e := by
    apply (secEquiv V _).injective
    rw [secEquiv_resZ, Equiv.apply_symm_apply, hs]
  have h2 : ι = 0 := by
    rw [← he, ← h1, ← Category.assoc, kernel.condition, zero_comp]
  rw [← cancel_mono ι, h2, comp_zero, comp_zero]

variable {U₁ U₂ U₁₂ U : X.Opens} (h₁₂ : U₁₂ = U₁ ⊓ U₂) (hU : U = U₁ ⊔ U₂)

include h₁₂ in
lemma le₁ : U₁₂ ≤ U₁ := h₁₂ ▸ inf_le_left

include h₁₂ in
lemma le₂ : U₁₂ ≤ U₂ := h₁₂ ▸ inf_le_right

include hU in
lemma le₃ : U₁ ≤ U := hU ▸ le_sup_left

include hU in
lemma le₄ : U₂ ≤ U := hU ▸ le_sup_right

include h₁₂ in
lemma glue₂ (F : X.Modules) (s₁ : Γ(F, U₁)) (s₂ : Γ(F, U₂))
    (h : F.presheaf.map (homOfLE (le₁ h₁₂)).op s₁ = F.presheaf.map (homOfLE (le₂ h₁₂)).op s₂) :
    ∃ s : Γ(F, U), F.presheaf.map (homOfLE (le₃ hU)).op s = s₁ ∧
      F.presheaf.map (homOfLE (le₄ hU)).op s = s₂ := by
  subst h₁₂
  let 𝓕 : TopCat.Sheaf Ab.{u} X := ⟨F.presheaf, F.isSheaf⟩
  let V : Bool → X.Opens := fun b => if b then U₁ else U₂
  let sf : ∀ b, Γ(F, V b) := fun b => match b with
    | true => s₁
    | false => s₂
  obtain ⟨s, hs, -⟩ := 𝓕.existsUnique_gluing' V U
    (fun b => match b with
      | true => homOfLE (le₃ hU)
      | false => homOfLE (le₄ hU))
    (by
      rw [hU, sup_le_iff]
      exact ⟨le_iSup V true, le_iSup V false⟩) sf (by
      rintro (_ | _) (_ | _)
      · rfl
      · have h1 := congrArg (F.presheaf.map (eqToHom (inf_comm U₂ U₁)).op) h
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp] at h1
        exact h1.symm
      · exact h
      · rfl)
  exact ⟨s, hs true, hs false⟩

include hU in
lemma unique₂ (F : X.Modules) (s t : Γ(F, U))
    (h₁ : F.presheaf.map (homOfLE (le₃ hU)).op s = F.presheaf.map (homOfLE (le₃ hU)).op t)
    (h₂ : F.presheaf.map (homOfLE (le₄ hU)).op s = F.presheaf.map (homOfLE (le₄ hU)).op t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq₂ (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
    (homOfLE (le₃ hU)) (homOfLE (le₄ hU)) hU.le s t h₁ h₂

-- The Mayer–Vietoris sequence of module sheaves.
def mvSC : ShortComplex X.Modules :=
  ShortComplex.mk (biprod.lift (resZ (le₁ h₁₂)) (-resZ (le₂ h₁₂)))
    (biprod.desc (resZ (le₃ hU)) (resZ (le₄ hU))) (by
      rw [biprod.lift_desc, Preadditive.neg_comp, resZ_comp, resZ_comp, add_neg_cancel])

/-- **Mayer–Vietoris sequence of module sheaves.** For open subsets `U₁` and `U₂` of a scheme, the
sequence `0 → Zf (U₁ ⊓ U₂) → Zf U₁ ⊞ Zf U₂ → Zf (U₁ ⊔ U₂) → 0` is short exact, where `Zf U` is the
module sheaf representing sections over `U`, the first map has the components restriction and minus
restriction, and the second map is given by the restrictions. -/
lemma mvSC_shortExact : (mvSC h₁₂ hU).ShortExact := by
  have hf : Mono (mvSC h₁₂ hU).f := by
    have h1 : (mvSC h₁₂ hU).f ≫ biprod.fst = resZ (le₁ h₁₂) := biprod.lift_fst _ _
    have h2 : Mono ((mvSC h₁₂ hU).f ≫ biprod.fst) := by
      rw [h1]
      exact mono_resZ _
    exact mono_of_mono _ biprod.fst
  have key : ∀ {F : X.Modules} (k : (mvSC h₁₂ hU).X₂ ⟶ F), (mvSC h₁₂ hU).f ≫ k = 0 →
      ∃ l : (mvSC h₁₂ hU).X₃ ⟶ F, (mvSC h₁₂ hU).g ≫ l = k := by
    intro F k hk
    change Zf U₁ ⊞ Zf U₂ ⟶ F at k
    let k₁ : Zf U₁ ⟶ F := biprod.inl ≫ k
    let k₂ : Zf U₂ ⟶ F := biprod.inr ≫ k
    have h3 : resZ (le₁ h₁₂) ≫ k₁ = resZ (le₂ h₁₂) ≫ k₂ := by
      have h4 : biprod.lift (resZ (le₁ h₁₂)) (-resZ (le₂ h₁₂)) = resZ (le₁ h₁₂) ≫ biprod.inl -
          resZ (le₂ h₁₂) ≫ biprod.inr := by
        apply biprod.hom_ext <;> simp
      change biprod.lift (resZ (le₁ h₁₂)) (-resZ (le₂ h₁₂)) ≫ k = 0 at hk
      rw [h4, Preadditive.sub_comp, Category.assoc, Category.assoc, sub_eq_zero] at hk
      exact hk
    obtain ⟨s, hs₁, hs₂⟩ := glue₂ h₁₂ hU F (secEquiv U₁ _ k₁) (secEquiv U₂ _ k₂) (by
      rw [← secEquiv_resZ, ← secEquiv_resZ, h3])
    refine ⟨(secEquiv U _).symm s, ?_⟩
    change biprod.desc (resZ (le₃ hU)) (resZ (le₄ hU)) ≫ (secEquiv U _).symm s = k
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc]
      apply (secEquiv U₁ _).injective
      rw [secEquiv_resZ, Equiv.apply_symm_apply, hs₁]
    · rw [biprod.inr_desc_assoc]
      apply (secEquiv U₂ _).injective
      rw [secEquiv_resZ, Equiv.apply_symm_apply, hs₂]
  have hg : Epi (mvSC h₁₂ hU).g := by
    refine ⟨fun {F} a b hab => ?_⟩
    change Zf U ⟶ F at a b
    change biprod.desc (resZ (le₃ hU)) (resZ (le₄ hU)) ≫ a =
      biprod.desc (resZ (le₃ hU)) (resZ (le₄ hU)) ≫ b at hab
    apply (secEquiv U _).injective
    apply unique₂ hU
    · rw [← secEquiv_resZ, ← secEquiv_resZ]
      have := congrArg (biprod.inl ≫ ·) hab
      simpa using congrArg (secEquiv U₁ _) this
    · rw [← secEquiv_resZ, ← secEquiv_resZ]
      have := congrArg (biprod.inr ≫ ·) hab
      simpa using congrArg (secEquiv U₂ _) this
  refine { exact := ?_ }
  refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' _ _ fun k hk => ?_)
  exact ⟨(key k hk).choose, (key k hk).choose_spec⟩

end MayerVietoris

section Comparison

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (O : Y.Opens) {B : Type u} (r : B → Γ(Y, O))

-- The inverse image of an open, cut by a fixed open.
def cutI (U : X.Opens) : Y.Opens := p ⁻¹ᵁ U ⊓ O

lemma cutI_le (U : X.Opens) : cutI p O U ≤ p ⁻¹ᵁ U := inf_le_left

-- The restrictions of the given sections.
def rr (U : X.Opens) (b : B) : Γ(Y, cutI p O U) :=
  Y.presheaf.map (homOfLE (inf_le_right : cutI p O U ≤ O)).op (r b)

-- The comparison maps between the module sheaves representing sections.
def sig (U : X.Opens) (b : B) : Zf (cutI p O U) ⟶ (Scheme.Modules.pullback p).obj (Zf U) :=
  (secEquiv _ _).symm (rr p O r U b • pull p (cutI_le p O U) (Zf U) (one U))

lemma pull_naturality {U : X.Opens} {V : Y.Opens} (h : V ≤ p ⁻¹ᵁ U) {F G : X.Modules}
    (φ : F ⟶ G) (m : Γ(F, U)) :
    ((Scheme.Modules.pullback p).map φ).app V (pull p h F m) = pull p h G (φ.app U m) := by
  have h1 := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality φ
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) h1) m)
  have h3 := congr($(((Scheme.Modules.pullback p).map φ).mapPresheaf.naturality (homOfLE h).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U m))
  refine h3.trans ?_
  exact congrArg (((Scheme.Modules.pullback p).obj G).presheaf.map (homOfLE h).op) h2.symm

lemma pull_res {U U' : X.Opens} {V V' : Y.Opens} (h : V ≤ p ⁻¹ᵁ U) (h' : V' ≤ p ⁻¹ᵁ U')
    (i : U' ≤ U) (j : V' ≤ V) (F : X.Modules) (m : Γ(F, U)) :
    ((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE j).op (pull p h F m) =
      pull p h' F (F.presheaf.map (homOfLE i).op m) := by
  have h1 := congr($(((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
    F).mapPresheaf.naturality (homOfLE i).op) m)
  refine Eq.trans ?_ (congrArg (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE h').op)
    h1.symm)
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _)
  refine (congr($(((Scheme.Modules.pullback p).obj F).presheaf.map_comp _ _) _)).symm.trans ?_
  refine Eq.trans ?_ (congr($(((Scheme.Modules.pullback p).obj F).presheaf.map_comp _ _) _))
  rfl

lemma cutI_mono {U U' : X.Opens} (i : U' ≤ U) : cutI p O U' ≤ cutI p O U :=
  inf_le_inf_right _ (p.preimage_mono i)

lemma resZ_sig {U U' : X.Opens} (i : U' ≤ U) (b : B) :
    resZ (cutI_mono p O i) ≫ sig p O r U b =
      sig p O r U' b ≫ (Scheme.Modules.pullback p).map (resZ i) := by
  apply (secEquiv _ _).injective
  rw [secEquiv_resZ, secEquiv_comp, sig, sig, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine (Scheme.Modules.map_smul _ _ _ _).trans ?_
  refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul _ _ _).symm
  rw [pull_naturality]
  refine congrArg₂ (· • ·) ?_ ?_
  · refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
    exact (congr($(Y.presheaf.map_comp _ _) (r b))).symm
  · refine (pull_res p (cutI_le p O U) (cutI_le p O U') i (cutI_mono p O i) _ _).trans ?_
    congr 1
    have h1 := secEquiv_eq (resZ i)
    rw [← h1, resZ, Equiv.apply_symm_apply]

/-- **Comparison of cohomology with the cohomology of a flat pullback.** Let `p : Y ⟶ X` be a flat
morphism of schemes, `r b` a family of functions on an open subset `O` of `Y`, `F` a module sheaf on
`X` and `U` an open subset of `X`. The statement that, in every degree `n`, every class in
`Extⁿ(Zf (p⁻¹(U) ⊓ O), p^* F)` is `∑ b, r b • p^*(x b)` for a unique finitely supported family of
classes `x b` in `Extⁿ(Zf U, F)`. -/
def Good [Flat p] (F : X.Modules) (U : X.Opens) : Prop :=
  ∀ n, Function.Bijective (psi (Scheme.Modules.pullback p) (sig p O r U) F n)

-- Mayer–Vietoris step.
lemma Good.sup [Flat p] {F : X.Modules} {U₁ U₂ U₁₂ U : X.Opens} (h₁₂ : U₁₂ = U₁ ⊓ U₂)
    (hU : U = U₁ ⊔ U₂) (g₁ : Good p O r F U₁) (g₂ : Good p O r F U₂) (g₁₂ : Good p O r F U₁₂) :
    Good p O r F U := by
  have h₁₂' : cutI p O U₁₂ = cutI p O U₁ ⊓ cutI p O U₂ := by
    subst h₁₂
    ext z
    simp [cutI]
    tauto
  have hU' : cutI p O U = cutI p O U₁ ⊔ cutI p O U₂ := by
    subst hU
    ext z
    simp [cutI]
    tauto
  let t : B → (Zf (cutI p O U₁) ⊞ Zf (cutI p O U₂) ⟶
      (Scheme.Modules.pullback p).obj (Zf U₁ ⊞ Zf U₂)) := fun b =>
    biprod.desc (sig p O r U₁ b ≫ (Scheme.Modules.pullback p).map biprod.inl)
      (sig p O r U₂ b ≫ (Scheme.Modules.pullback p).map biprod.inr)
  have g : ∀ n, Function.Bijective (psi (Scheme.Modules.pullback p) t F n) := fun n =>
    bijective_psi_biprod _ (sig p O r U₁) (sig p O r U₂) t (fun b => biprod.inl_desc _ _)
      (fun b => biprod.inr_desc _ _) F n (g₁ n) (g₂ n)
  let φ : B → (mvSC h₁₂' hU' ⟶ (mvSC h₁₂ hU).map (Scheme.Modules.pullback p)) := fun b =>
    { τ₁ := sig p O r U₁₂ b
      τ₂ := t b
      τ₃ := sig p O r U b
      comm₁₂ := by
        change sig p O r U₁₂ b ≫ (Scheme.Modules.pullback p).map
          (biprod.lift (resZ (le₁ h₁₂)) (-resZ (le₂ h₁₂))) =
          biprod.lift (resZ (le₁ h₁₂')) (-resZ (le₂ h₁₂')) ≫ t b
        have e₁ := resZ_sig p O r (le₁ h₁₂) b
        have e₂ := resZ_sig p O r (le₂ h₁₂) b
        have h4 : biprod.lift (resZ (le₁ h₁₂)) (-resZ (le₂ h₁₂)) = resZ (le₁ h₁₂) ≫ biprod.inl -
            resZ (le₂ h₁₂) ≫ biprod.inr := by
          apply biprod.hom_ext <;> simp
        rw [h4, biprod.lift_desc, Functor.map_sub, Functor.map_comp, Functor.map_comp,
          Preadditive.comp_sub, ← Category.assoc, ← e₁, ← Category.assoc, ← e₂,
          Preadditive.neg_comp,
          Category.assoc, Category.assoc, sub_eq_add_neg]
      comm₂₃ := by
        change t b ≫ (Scheme.Modules.pullback p).map
          (biprod.desc (resZ (le₃ hU)) (resZ (le₄ hU))) =
          biprod.desc (resZ (le₃ hU')) (resZ (le₄ hU')) ≫ sig p O r U b
        have e₁ := resZ_sig p O r (le₃ hU) b
        have e₂ := resZ_sig p O r (le₄ hU) b
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, Category.assoc, ← Functor.map_comp,
            biprod.inl_desc, ← e₁]
        · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, Category.assoc, ← Functor.map_comp,
            biprod.inr_desc, ← e₂] }
  exact bijective_psi₃ (Scheme.Modules.pullback p) (mvSC_shortExact h₁₂ hU)
    (mvSC_shortExact h₁₂' hU') φ F g₁₂ g

lemma qc_pullback {A C : CommRingCat.{u}} (g : A ⟶ C) (G : (Spec A).Modules) (hG : qc A G) :
    qc C ((Scheme.Modules.pullback (Spec.map g)).obj G) := by
  obtain ⟨M, ⟨a⟩⟩ := hG
  exact ⟨(ModuleCat.extendScalars g.hom).obj M,
    ⟨((AffineCoefficientModules.pullbackTildeIso g).app M).symm ≪≫
      (Scheme.Modules.pullback (Spec.map g)).mapIso a⟩⟩

/-- **Pullbacks of quasi-coherent modules are acyclic over affine open subsets.** Let `p : Y ⟶ X` be
a morphism of schemes, `F` a quasi-coherent module sheaf on `X`, and `U` and `W` affine open subsets
of `X` and `Y` with `W ≤ p⁻¹(U)`. The pullback `p^* F` is acyclic over `W` (`acy`). -/
lemma acy_pullback (F : X.Modules) (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F)
    {U : X.Opens} {W : Y.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ p ⁻¹ᵁ U) :
    acy W ((Scheme.Modules.pullback p).obj F) := by
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : W = hW.fromSpec ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, hW.opensRange_fromSpec]
  have h2 : qc _ ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F) :=
    (qc_iff _).2 (Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec F)
  have h3 := qc_pullback (p.appLE U W h) _ h2
  have h4 : qc _ ((Scheme.Modules.restrictFunctor hW.fromSpec).obj
      ((Scheme.Modules.pullback p).obj F)) :=
    (tilde.functor _).essImage.prop_of_iso
      ((restrictPullbackIso p (p.appLE U W h) hU.fromSpec hW.fromSpec
        (IsAffineOpen.SpecMap_appLE_fromSpec p hU hW h)).app F).symm h3
  have h5 := van_image hW.fromSpec ⊤ n ((Scheme.Modules.pullback p).obj F) (van_top n _ _ h4)
  rwa [← h1] at h5

-- Degree zero classes are sections.
def secAdd (U : X.Opens) (F : X.Modules) : Ext (Zf U) F 0 ≃+ Γ(F, U) where
  toEquiv := Ext.addEquiv₀.toEquiv.trans (secEquiv U F)
  map_add' x y := by
    change secEquiv U F (Ext.addEquiv₀ (x + y)) = _
    rw [map_add, secEquiv_add]
    rfl

lemma secAdd_mk₀ (U : X.Opens) (F : X.Modules) (f : Zf U ⟶ F) :
    secAdd U F (Ext.mk₀ f) = secEquiv U F f := by
  change secEquiv U F (Ext.addEquiv₀ (Ext.mk₀ f)) = _
  congr 1
  exact Ext.addEquiv₀.apply_symm_apply f

lemma secAdd_term [Flat p] (F : X.Modules) (U : X.Opens) (b : B) (x : Ext (Zf U) F 0) :
    secAdd (cutI p O U) _ (term (Scheme.Modules.pullback p) (sig p O r U b) F 0 x) =
      rr p O r U b • pull p (cutI_le p O U) F (secAdd U F x) := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [term_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, secAdd_mk₀, secAdd_mk₀, secEquiv_comp,
    sig, Equiv.apply_symm_apply]
  refine (Scheme.Modules.Hom.app_smul _ _ _).trans ?_
  rw [pull_naturality, secEquiv_eq f]

-- The affine case.
lemma good_affine [Flat p] (F : X.Modules)
    (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F) (U : X.Opens)
    (hU : IsAffineOpen U) (hW : IsAffineOpen (cutI p O U))
    (hb : letI := (p.appLE U (cutI p O U) (cutI_le p O U)).hom.toAlgebra;
      ∃ b : Module.Basis B Γ(X, U) Γ(Y, cutI p O U), ⇑b = rr p O r U) : Good p O r F U := by
  intro n
  obtain _ | n := n
  · have h1 := pull_bijective p hU hW (cutI_le p O U) (rr p O r U) hb F hF
    let ε : (B →₀ Ext (Zf U) F 0) ≃ (B →₀ Γ(F, U)) :=
      Finsupp.mapRange.equiv (secAdd U F).toEquiv (map_zero (secAdd U F))
    refine (Function.Bijective.of_comp_iff' (secAdd (cutI p O U) _).bijective _).1 ?_
    have h2 : (secAdd (cutI p O U) _) ∘ (psi (Scheme.Modules.pullback p) (sig p O r U) F 0) =
        (fun m : B →₀ Γ(F, U) => m.sum fun b x => rr p O r U b • pull p (cutI_le p O U) F x) ∘
          ε := by
      funext x
      change secAdd _ _ (x.sum fun b y => term _ (sig p O r U b) F 0 y) = _
      rw [Finsupp.sum, map_sum]
      refine Eq.trans ?_ (Finsupp.sum_mapRange_index (f := secAdd U F) (hf := map_zero _) (g := x)
        (h := fun b (m : Γ(F, U)) => rr p O r U b • pull p (cutI_le p O U) F m) (fun b => by
          rw [map_zero, smul_zero])).symm
      exact Finset.sum_congr rfl fun b _ => secAdd_term p O r F U b (x b)
    rw [h2]
    exact h1.comp ε.bijective
  · have h1 := acy_of_isAffineOpen F hF hU (n + 1) (by omega)
    have h2 := acy_pullback p F hF hU hW (cutI_le p O U) (n + 1) (by omega)
    constructor
    · intro x y _
      ext b
      rw [h1 (x b), h1 (y b)]
    · intro y
      exact ⟨0, by rw [h2 y, map_zero]⟩

/-- **Flat base change over finite unions of affine open subsets.** Let `p : Y ⟶ X` be a flat
morphism of schemes, `F` a quasi-coherent module sheaf on `X`, and `r b` a family of functions on an
open subset `O` of `Y`. Assume that the intersection of two affine open subsets of `X` is affine and
that, for every affine open subset `U` of `X`, the open subset `p⁻¹(U) ⊓ O` is affine and the
restrictions of the `r b` form a basis of its ring of functions over `Γ(X, U)`. Then the comparison
of cohomology `Good` holds for `F` over every union of finitely many affine open subsets of `X`. -/
theorem good_iSup [Flat p] (F : X.Modules)
    (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F)
    (hinf : ∀ U V : X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
    (hW : ∀ U, IsAffineOpen U → IsAffineOpen (cutI p O U))
    (hb : ∀ U, IsAffineOpen U → letI := (p.appLE U (cutI p O U) (cutI_le p O U)).hom.toAlgebra;
      ∃ b : Module.Basis B Γ(X, U) Γ(Y, cutI p O U), ⇑b = rr p O r U) (n : ℕ) :
    ∀ V : Fin n → X.Opens, (∀ i, IsAffineOpen (V i)) → Good p O r F (⨆ i, V i) := by
  induction n with
  | zero =>
    intro V _
    have h0 : (⨆ i, V i) = ⊥ := by simp
    rw [h0]
    exact good_affine p O r F hF ⊥ (isAffineOpen_bot X) (hW _ (isAffineOpen_bot X))
      (hb _ (isAffineOpen_bot X))
  | succ n ih =>
    intro V hV
    refine Good.sup p O r (U₁ := ⨆ i : Fin n, V i.castSucc) (U₂ := V (Fin.last n))
      (U₁₂ := ⨆ i : Fin n, V i.castSucc ⊓ V (Fin.last n)) ?_ ?_ (ih _ fun i => hV _)
      (good_affine p O r F hF _ (hV _) (hW _ (hV _)) (hb _ (hV _)))
      (ih _ fun i => hinf _ _ (hV _) (hV _))
    · rw [iSup_inf_eq]
    · exact le_antisymm (iSup_le fun i => by
        obtain ⟨j, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
        · exact le_sup_of_le_left (le_iSup (fun j : Fin n => V j.castSucc) j)
        · exact le_sup_right) (sup_le (iSup_le fun i => le_iSup V _) (le_iSup V _))

end Comparison

end

end MathlibExt.AlgebraicGeometry.FlatBaseChange

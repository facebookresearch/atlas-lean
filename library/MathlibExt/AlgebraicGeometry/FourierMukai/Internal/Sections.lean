/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso
public import MathlibExt.AlgebraicGeometry.SphericalTwists.FlatBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Complexes of sections and Mayer–Vietoris induction

A natural transformation between presheaves of complexes on a scheme that satisfy Mayer–Vietoris
(`IsMV`) and that is a quasi-isomorphism over the affine open subsets is a quasi-isomorphism over
every quasi-compact and quasi-separated open subset (`quasiIso_of_isMV`). The complexes of sections
of a complex of flasque module sheaves (`secM`, `secC`) satisfy Mayer–Vietoris (`isMV_secC`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
  CategoryTheory.ComposableArrows HomologicalComplex

universe u v w v' w'

namespace MathlibExt.AlgebraicGeometry.FourierMukai.Internal

open FlatBaseChange FlasqueModules SectionExt

noncomputable section

section General

variable {D : Type w} [Category.{v} D] [Abelian D]

/-- **Two out of three for the first term.** In a morphism of short exact sequences of cochain
complexes, the first component is a quasi-isomorphism if the two others are. -/
private theorem quasiIso_τ₁ {S₁ S₂ : ShortComplex (CochainComplex D ℤ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₁ := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hij : (ComplexShape.up ℤ).Rel (j - 1) j := by simp
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (HomologySequence.composableArrows₅_exact hS₁ (j - 1) j hij).δ₀
    (HomologySequence.composableArrows₅_exact hS₂ (j - 1) j hij).δ₀
    (δ₀Functor.map (HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ (j - 1) j hij))
    (inferInstance : Epi (homologyMap φ.τ₂ (j - 1)))
    (inferInstance : IsIso (homologyMap φ.τ₃ (j - 1)))
    (inferInstance : IsIso (homologyMap φ.τ₂ j))
    (inferInstance : Mono (homologyMap φ.τ₃ j))

/-- The split exact sequence of a biproduct. -/
@[simps]
private def biprodSC (A B : CochainComplex D ℤ) : ShortComplex (CochainComplex D ℤ) :=
  ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B) (by simp)

private lemma biprodSC_shortExact (A B : CochainComplex D ℤ) : (biprodSC A B).ShortExact :=
  ShortComplex.Splitting.shortExact
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }

private lemma quasiIso_biprod_map {A B A' B' : CochainComplex D ℤ} (f : A ⟶ A') (g : B ⟶ B')
    (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso (biprod.map f g) := by
  let φ : biprodSC A B ⟶ biprodSC A' B' :=
    { τ₁ := f
      τ₂ := biprod.map f g
      τ₃ := g
      comm₁₂ := (biprod.inl_map f g).symm
      comm₂₃ := biprod.map_snd f g }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂ φ (biprodSC_shortExact A B)
    (biprodSC_shortExact A' B') hf hg

end General

variable {X : Scheme.{u}}

section Seq

variable {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E]
  (F : (X.Opens)ᵒᵖ ⥤ E) {U₁ U₂ U₁₂ U : X.Opens} (h₁₂ : U₁₂ = U₁ ⊓ U₂) (hU : U = U₁ ⊔ U₂)

/-- The Mayer–Vietoris sequence of a presheaf. -/
@[simps]
def mvC : ShortComplex E :=
  ShortComplex.mk (biprod.lift (F.map (homOfLE (le₃ hU)).op) (F.map (homOfLE (le₄ hU)).op))
    (biprod.desc (F.map (homOfLE (le₁ h₁₂)).op) (-F.map (homOfLE (le₂ h₁₂)).op)) (by
      rw [biprod.lift_desc, Preadditive.comp_neg, ← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp,
        homOfLE_comp, homOfLE_comp, add_neg_cancel])

variable {E' : Type*} [Category* E'] [Preadditive E'] [HasBinaryBiproducts E'] (Θ : E ⥤ E')
  [Θ.Additive]

/-- The image of the Mayer–Vietoris sequence under an additive functor. -/
private def mvCompIso : (mvC F h₁₂ hU).map Θ ≅ mvC (F ⋙ Θ) h₁₂ hU :=
  haveI := Θ.preservesFiniteBiproductsOfAdditive
  haveI : PreservesBinaryBiproducts Θ := preservesBinaryBiproducts_of_preservesBiproducts Θ
  ShortComplex.isoMk (Iso.refl _) (Θ.mapBiprod _ _) (Iso.refl _)
    ((Category.id_comp _).trans (biprod.map_lift_mapBiprod Θ _ _ _ _).symm)
    (((congrArg ((Θ.mapBiprod _ _).hom ≫ biprod.desc _ ·) (Θ.map_neg).symm).trans
      (biprod.mapBiprod_hom_desc Θ _ _ _ _)).trans (Category.comp_id _).symm)

end Seq

variable {D : Type w} [Category.{v} D] [Abelian D]

section Def

variable (F : (X.Opens)ᵒᵖ ⥤ CochainComplex D ℤ) {U₁ U₂ U₁₂ U : X.Opens} (h₁₂ : U₁₂ = U₁ ⊓ U₂)
  (hU : U = U₁ ⊔ U₂)

/-- All sequences `0 → F (U₁ ⊔ U₂) → F U₁ ⊞ F U₂ → F (U₁ ⊓ U₂) → 0` are short exact. -/
def IsMV : Prop :=
  ∀ (U₁ U₂ U₁₂ U : X.Opens) (h₁₂ : U₁₂ = U₁ ⊓ U₂) (hU : U = U₁ ⊔ U₂), (mvC F h₁₂ hU).ShortExact

variable {F} {G : (X.Opens)ᵒᵖ ⥤ CochainComplex D ℤ} (α : F ⟶ G)

/-- The morphism of Mayer–Vietoris sequences attached to a natural transformation. -/
@[simps]
private def mvMap : mvC F h₁₂ hU ⟶ mvC G h₁₂ hU where
  τ₁ := α.app (op U)
  τ₂ := biprod.map (α.app (op U₁)) (α.app (op U₂))
  τ₃ := α.app (op U₁₂)
  comm₁₂ := by
    change α.app (op U) ≫ biprod.lift _ _ = biprod.lift _ _ ≫ biprod.map _ _
    apply biprod.hom_ext <;> simp
  comm₂₃ := by
    change biprod.map _ _ ≫ biprod.desc _ _ = biprod.desc _ _ ≫ α.app (op U₁₂)
    apply biprod.hom_ext' <;> simp

end Def

variable {F G : (X.Opens)ᵒᵖ ⥤ CochainComplex D ℤ} (hF : IsMV F) (hG : IsMV G) (α : F ⟶ G)

include hF hG in
private lemma quasiIso_sup {U₁ U₂ U₁₂ U : X.Opens} (h₁₂ : U₁₂ = U₁ ⊓ U₂) (hU : U = U₁ ⊔ U₂)
    (h₁ : QuasiIso (α.app (op U₁))) (h₂ : QuasiIso (α.app (op U₂)))
    (h₃ : QuasiIso (α.app (op U₁₂))) : QuasiIso (α.app (op U)) :=
  quasiIso_τ₁ (mvMap h₁₂ hU α) (hF _ _ _ _ h₁₂ hU) (hG _ _ _ _ h₁₂ hU)
    (quasiIso_biprod_map _ _ h₁ h₂) h₃

variable (W : X.Opens) (h : ∀ U : X.Opens, IsAffineOpen U → U ≤ W → QuasiIso (α.app (op U)))

include hF hG h in
private lemma quasiIso_iSup_basicOpen {A : X.Opens} (hA : IsAffineOpen A) (hAW : A ≤ W) (n : ℕ) :
    ∀ f : Fin n → Γ(X, A), QuasiIso (α.app (op (⨆ i, X.basicOpen (f i)))) := by
  induction n with
  | zero =>
    intro f
    have h0 : (⨆ i, X.basicOpen (f i)) = ⊥ := by simp
    rw [h0]
    exact h ⊥ (isAffineOpen_bot X) bot_le
  | succ n ih =>
    intro f
    refine quasiIso_sup hF hG α (U₁ := ⨆ i : Fin n, X.basicOpen (f i.castSucc))
      (U₂ := X.basicOpen (f (Fin.last n)))
      (U₁₂ := ⨆ i : Fin n, X.basicOpen (f i.castSucc * f (Fin.last n))) ?_ ?_ (ih _)
      (h _ (hA.basicOpen _) ((X.basicOpen_le _).trans hAW)) (ih _)
    · rw [iSup_inf_eq]
      simp only [Scheme.basicOpen_mul]
    · exact le_antisymm (iSup_le fun i => by
        obtain ⟨j, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
        · exact le_sup_of_le_left (le_iSup (fun j : Fin n => X.basicOpen (f j.castSucc)) j)
        · exact le_sup_right) (sup_le (iSup_le fun i => le_iSup (fun i => X.basicOpen (f i)) _)
          (le_iSup (fun i => X.basicOpen (f i)) _))

include hF hG h in
private lemma quasiIso_of_le_affine {A : X.Opens} (hA : IsAffineOpen A) (hAW : A ≤ W) {U : X.Opens}
    (hUA : U ≤ A) (hU : IsCompact (U : Set X)) : QuasiIso (α.app (op U)) := by
  have h1 : ∀ x : U, ∃ f : Γ(X, A), X.basicOpen f ≤ U ∧ (x : X) ∈ X.basicOpen f := fun x =>
    hA.exists_basicOpen_le x (hUA x.2)
  choose f hf hxf using h1
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover (fun x : U => (X.basicOpen (f x) : Set X))
    (fun x => (X.basicOpen (f x)).2) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxf ⟨x, hx⟩⟩)
  let e := t.equivFin
  have h2 : U = ⨆ i, X.basicOpen (f (e.symm i)) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
      refine Opens.mem_iSup.2 ⟨e ⟨y, hy⟩, ?_⟩
      simpa using hxy
    · exact iSup_le fun i => hf _
  rw [h2]
  exact quasiIso_iSup_basicOpen hF hG α W h hA hAW _ _

include hF hG h in
/-- For `IsMV` presheaves a quasi-isomorphism on affine opens of `W` is one on qcqs opens of `W`. -/
theorem quasiIso_of_isMV {U : X.Opens} (hUW : U ≤ W) (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) : QuasiIso (α.app (op U)) := by
  have key : ∀ S : X.Opens, IsCompact (S : Set X) → S ≤ U → QuasiIso (α.app (op S)) := by
    intro S hS
    refine compact_open_induction_on (P := fun S => S ≤ U → QuasiIso (α.app (op S))) S hS ?_ ?_
    · intro _
      exact h ⊥ (isAffineOpen_bot X) bot_le
    · intro S hS A ih hSU
      have hAU : (A : X.Opens) ≤ U := le_sup_right.trans hSU
      have hSU' : S ≤ U := le_sup_left.trans hSU
      refine quasiIso_sup hF hG α rfl rfl (ih hSU') (h _ A.2 (hAU.trans hUW)) ?_
      refine quasiIso_of_le_affine hF hG α W h A.2 (hAU.trans hUW) inf_le_right ?_
      exact hU' _ _ hSU' S.2 hS hAU (A : X.Opens).2 A.2.isCompact
  exact key U hU le_rfl

variable {T : Scheme.{u}} {A : CommRingCat.{u}}

/-- Sections of a module sheaf over `W`, as a type attached to a ring homomorphism. -/
def SecT (W : T.Opens) (_ : A ⟶ Γ(T, W)) (F : T.Modules) : Type u := Γ(F, W)

/-- The sections of a module sheaf form an additive group. -/
instance instAddCommGroupSecT (W : T.Opens) (ψ : A ⟶ Γ(T, W)) (F : T.Modules) :
    AddCommGroup (SecT W ψ F) :=
  inferInstanceAs (AddCommGroup Γ(F, W))

/-- The sections of a module sheaf as a module, by restriction of scalars. -/
instance instModuleSecT (W : T.Opens) (ψ : A ⟶ Γ(T, W)) (F : T.Modules) : Module A (SecT W ψ F) :=
  Module.compHom Γ(F, W) ψ.hom

/-- The functor that sends a module sheaf to its sections over `W`, as an `A`-module through `ψ`. -/
def secM (W : T.Opens) (ψ : A ⟶ Γ(T, W)) : T.Modules ⥤ ModuleCat.{u} A where
  obj F := ModuleCat.of A (SecT W ψ F)
  map {F G} f := ModuleCat.ofHom (X := SecT W ψ F) (Y := SecT W ψ G)
    { toFun := fun s => f.app W s
      map_add' := fun s t => map_add (f.app W).hom s t
      map_smul' := fun a s => Scheme.Modules.Hom.app_smul f (ψ a) s }

/-- The functor of sections `secM` is additive. -/
instance instAdditiveSecM (W : T.Opens) (ψ : A ⟶ Γ(T, W)) : (secM W ψ).Additive where
  map_add := rfl

/-- The restriction of sections to a smaller open subset. -/
def secRes {W W' : T.Opens} (i : W' ≤ W) (ψ : A ⟶ Γ(T, W)) (ψ' : A ⟶ Γ(T, W'))
    (h : ψ ≫ T.presheaf.map (homOfLE i).op = ψ') : secM W ψ ⟶ secM W' ψ' where
  app F := ModuleCat.ofHom (X := SecT W ψ F) (Y := SecT W' ψ' F)
    { toFun := fun s => F.presheaf.map (homOfLE i).op s
      map_add' := fun s t => map_add (F.presheaf.map (homOfLE i).op).hom s t
      map_smul' := fun a s => by
        subst h
        exact Scheme.Modules.map_smul F (homOfLE i) (ψ a) s }
  naturality F G f := by
    ext s
    exact (congr($(f.mapPresheaf.naturality (homOfLE i).op) s)).symm

variable {T₀ : T.Opens} (φ : A ⟶ Γ(T, T₀))

/-- The restriction of `φ` to `U ⊓ T₀`. -/
def rφ (U : T.Opens) : A ⟶ Γ(T, U ⊓ T₀) :=
  φ ≫ T.presheaf.map (homOfLE (inf_le_right : U ⊓ T₀ ≤ T₀)).op

/-- The restrictions of `φ` are compatible with restriction of functions. -/
private lemma rφ_res {U U' : T.Opens} (i : U' ≤ U) :
    rφ φ U ≫ T.presheaf.map (homOfLE (inf_le_inf_right T₀ i)).op = rφ φ U' := by
  rw [rφ, rφ, Category.assoc, ← Functor.map_comp]
  rfl

/-- The sections over the open subsets `U ⊓ T₀`, as a functor of `U`. -/
def secF : (T.Opens)ᵒᵖ ⥤ T.Modules ⥤ ModuleCat.{u} A where
  obj U := secM (U.unop ⊓ T₀) (rφ φ U.unop)
  map {U V} i := secRes (inf_le_inf_right T₀ i.unop.le) _ _ (by exact rφ_res φ i.unop.le)
  map_id U := by
    ext F s
    exact congr($(F.presheaf.map_id _) s)
  map_comp f g := by
    ext F s
    exact congr($(F.presheaf.map_comp _ _) s)

/-- The functors of sections `secF` are additive. -/
instance instAdditiveSecF (U : (T.Opens)ᵒᵖ) : ((secF φ).obj U).Additive :=
  inferInstanceAs (secM (U.unop ⊓ T₀) (rφ φ U.unop)).Additive

/-- The presheaf of complexes of `A`-modules that sends `U` to the sections of `J` over `U ⊓ T₀`. -/
def secC (J : CochainComplex T.Modules ℤ) : (T.Opens)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} A) ℤ where
  obj U := (((secF φ).obj U).mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  map i := (NatTrans.mapHomologicalComplex ((secF φ).map i) (ComplexShape.up ℤ)).app J
  map_id U := by
    ext n s
    exact congr($((J.X n).presheaf.map_id _) s)
  map_comp f g := by
    ext n s
    exact congr($((J.X n).presheaf.map_comp _ _) s)

/-- A criterion for the short exactness of a Mayer–Vietoris sequence of modules. -/
private lemma shortExact_biprod {M M₁ M₂ M₃ : ModuleCat.{u} A} (a : M ⟶ M₁) (b : M ⟶ M₂)
    (c : M₁ ⟶ M₃) (d : M₂ ⟶ M₃) (w : biprod.lift a b ≫ biprod.desc c (-d) = 0)
    (hglue : ∀ x y, c x = d y → ∃ s, a s = x ∧ b s = y)
    (huniq : ∀ s t, a s = a t → b s = b t → s = t) (hsurj : Function.Surjective c) :
    (ShortComplex.mk (biprod.lift a b) (biprod.desc c (-d)) w).ShortExact := by
  have hg : biprod.desc c (-d) = biprod.fst ≫ c - biprod.snd ≫ d := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc, Preadditive.comp_sub, biprod.inl_fst_assoc, biprod.inl_snd_assoc,
        zero_comp, sub_zero]
    · rw [biprod.inr_desc, Preadditive.comp_sub, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
        zero_comp, zero_sub]
  have hf₁ : ∀ s, (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) (biprod.lift a b s) = a s := fun s => by
    rw [← ModuleCat.comp_apply, biprod.lift_fst]
  have hf₂ : ∀ s, (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) (biprod.lift a b s) = b s := fun s => by
    rw [← ModuleCat.comp_apply, biprod.lift_snd]
  have h3 : ∀ z : (M₁ ⊞ M₂ :), z = (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) z) +
      (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) z) := fun z => by
    have h4 : 𝟙 (M₁ ⊞ M₂) = biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr := biprod.total.symm
    exact congr($h4 z)
  have hext : ∀ x y : (M₁ ⊞ M₂ :), (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) x = (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) y →
      (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) x = (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) y → x = y := by
    intro x y h₁ h₂
    rw [h3 x, h3 y, h₁, h₂]
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (biprod.desc c (-d) : M₁ ⊞ M₂ ⟶ M₃) x = 0 at hx
    rw [hg] at hx
    obtain ⟨s, hs₁, hs₂⟩ := hglue _ _ (sub_eq_zero.1 hx)
    exact ⟨s, hext _ _ ((hf₁ s).trans hs₁) ((hf₂ s).trans hs₂)⟩
  · refine (ModuleCat.mono_iff_injective _).2 fun s t hst => huniq s t ?_ ?_
    · exact (hf₁ s).symm.trans ((congrArg _ hst).trans (hf₁ t))
    · exact (hf₂ s).symm.trans ((congrArg _ hst).trans (hf₂ t))
  · refine (ModuleCat.epi_iff_surjective _).2 fun t => ?_
    obtain ⟨s, hs⟩ := hsurj t
    refine ⟨(biprod.inl : M₁ ⟶ M₁ ⊞ M₂) s, ?_⟩
    have h1 : (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ≫ biprod.desc c (-d) = c := biprod.inl_desc _ _
    exact (congr($h1 s)).trans hs

/-- **Mayer–Vietoris for flasque modules.** For a flasque module sheaf `F` and open subsets `U₁` and
`U₂` of `T`, the Mayer–Vietoris sequence of the sections of `F` is short exact. -/
private theorem mvC_shortExact (F : T.Modules) (hF : flq T F) {U₁ U₂ U₁₂ U : T.Opens}
    (h₁₂ : U₁₂ = U₁ ⊓ U₂) (hU : U = U₁ ⊔ U₂) :
    (mvC (secF φ ⋙ (evaluation _ _).obj F) h₁₂ hU).ShortExact := by
  have h₁₂' : U₁₂ ⊓ T₀ = (U₁ ⊓ T₀) ⊓ (U₂ ⊓ T₀) := by rw [h₁₂, inf_inf_distrib_right]
  have hU' : U ⊓ T₀ = (U₁ ⊓ T₀) ⊔ (U₂ ⊓ T₀) := by rw [hU, inf_sup_right]
  exact shortExact_biprod _ _ _ _ _ (fun x y h => glue₂ h₁₂' hU' F x y h)
    (fun s t h₁ h₂ => unique₂ hU' F s t h₁ h₂) (hF (le₁ h₁₂'))

/-- The complexes of sections of a complex of flasque module sheaves satisfy Mayer–Vietoris. -/
theorem isMV_secC (J : CochainComplex T.Modules ℤ) (hJ : ∀ n, flq T (J.X n)) :
    IsMV (secC φ J) := by
  intro U₁ U₂ U₁₂ U h₁₂ hU
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ShortComplex.shortExact_of_iso (mvCompIso (secC φ J) h₁₂ hU
    (HomologicalComplex.eval _ _ n)).symm (mvC_shortExact φ (J.X n) (hJ n) h₁₂ hU)

section Comp

variable {D : Type w} [Category.{v} D] [Abelian D] {D' : Type w'} [Category.{v'} D'] [Abelian D']

/-- Composition with an additive functor that preserves short exact sequences preserves `IsMV`. -/
theorem IsMV.comp
    {F : (T.Opens)ᵒᵖ ⥤ CochainComplex D ℤ} (hF : IsMV F)
    (Θ : CochainComplex D ℤ ⥤ CochainComplex D' ℤ) [Θ.Additive]
    (hΘ : ∀ S : ShortComplex (CochainComplex D ℤ), S.ShortExact → (S.map Θ).ShortExact) :
    IsMV (F ⋙ Θ) := by
  intro U₁ U₂ U₁₂ U h₁₂ hU
  exact ShortComplex.shortExact_of_iso (mvCompIso F h₁₂ hU Θ) (hΘ _ (hF U₁ U₂ U₁₂ U h₁₂ hU))

end Comp

end

end MathlibExt.AlgebraicGeometry.FourierMukai.Internal

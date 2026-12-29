/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FourierMukai.Internal.BaseChange
public import MathlibExt.AlgebraicGeometry.FourierMukai.Internal.TensorModels

/-!
# The projection formula on complexes

Let `p : T ⟶ V` be a flat, quasi-compact and quasi-separated morphism of schemes, `c` a cellular
complex of module sheaves on `V` with cellular affine models, `I` and `J` K-injective complexes with
injective terms and quasi-coherent cohomology on `T`, and `γ` a quasi-isomorphism from the total
tensor product of `p^* c` and `I` to `J`. The induced morphism from the total tensor product of `c`
and `p_* I` to `p_* J` is a quasi-isomorphism (`quasiIso_projγ`), and it is natural
(`projγ_naturality`). The total tensor product of `p^* c` and `I` has quasi-coherent cohomology,
which only uses that `p` is flat (`qcoh_tensor_pull`), and the direct image along a flat morphism
preserves K-injective complexes (`isKInjective_pushC`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite TopologicalSpace
  AlgebraicGeometry HomologicalComplex TensorProduct

universe u

namespace MathlibExt.AlgebraicGeometry.FourierMukai.Internal

open PullbackSections FlatBaseChange TensorSheaf CellularResolution CellularFlat CellularPullback
  BifunctorColimits DerivedAdjunction AffineVanishing CoherentClosure
open KernelComparison (PC)

noncomputable section

section TensorScalars

section Elements

variable {A : CommRingCat.{u}} {N M : CochainComplex (ModuleCat.{u} A) ℤ}

/-- The class of a pure tensor in a total tensor product. -/
private def tmulT (N M : CochainComplex (ModuleCat.{u} A) ℤ) (p q i : ℤ) (h : p + q = i) (y : N.X p)
    (x : M.X q) : (TR N M).X i :=
  ιMapBifunctor N M (curriedTensor (ModuleCat.{u} A)) (ComplexShape.up ℤ) p q i h
    (show (N.X p ⊗ M.X q : ModuleCat.{u} A) from y ⊗ₜ[A] x)

private lemma tmulT_add_right (p q i : ℤ) (h : p + q = i) (y : N.X p) (x x' : M.X q) :
    tmulT N M p q i h y (x + x') = tmulT N M p q i h y x + tmulT N M p q i h y x' :=
  (congrArg (ιMapBifunctor N M (curriedTensor (ModuleCat.{u} A)) (ComplexShape.up ℤ) p q i h)
    (TensorProduct.tmul_add y x x')).trans (map_add
      (ιMapBifunctor N M (curriedTensor (ModuleCat.{u} A)) (ComplexShape.up ℤ) p q i h).hom _ _)

private lemma TR_hom_ext {i : ℤ} {Z : ModuleCat.{u} A} {f g : (TR N M).X i ⟶ Z}
    (hfg : ∀ (p q : ℤ) (h : p + q = i) (y : N.X p) (x : M.X q),
      f (tmulT N M p q i h y x) = g (tmulT N M p q i h y x)) : f = g := by
  apply mapBifunctor.hom_ext
  intro p q h
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro y x
  exact hfg p q h y x

private lemma Tmap_tmulT {N' M' : CochainComplex (ModuleCat.{u} A) ℤ} (f : N ⟶ N') (g : M ⟶ M')
    (p q i : ℤ) (h : p + q = i) (y : N.X p) (x : M.X q) :
    (Tmap (curriedTensor (ModuleCat.{u} A)) f g).f i (tmulT N M p q i h y x) =
      tmulT N' M' p q i h (f.f p y) (g.f q x) :=
  congr($(ι_mapBifunctorMap f g (curriedTensor (ModuleCat.{u} A)) (ComplexShape.up ℤ) p q i h)
    (show (N.X p ⊗ M.X q : ModuleCat.{u} A) from y ⊗ₜ[A] x))

variable {X : Scheme.{u}} (W : X.Opens) (ψ : A ⟶ Γ(X, W)) {K L : CochainComplex X.Modules ℤ}

/-- The class of a tensor product of sections in a total tensor product. -/
private def tsecT (K L : CochainComplex X.Modules ℤ) (W : X.Opens) (p q i : ℤ) (h : p + q = i)
    (s : Γ(K.X p, W)) (t : Γ(L.X q, W)) : Γ((TX K L).X i, W) :=
  (ιMapBifunctor K L (curriedTensor X.Modules) (ComplexShape.up ℤ) p q i h).app W
    (Scheme.Modules.tensorSections s t)

private lemma pairC_tmulT (n : N ⟶ ((secM W ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (m : M ⟶ ((secM W ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) (p q i : ℤ)
    (h : p + q = i) (y : N.X p) (x : M.X q) :
    (pairC W ψ n m).f i (tmulT N M p q i h y x) =
      tsecT K L W p q i h (n.f p y) (m.f q x) :=
  congr($(ι_pairC W ψ n m p q i h) (show (N.X p ⊗ M.X q : ModuleCat.{u} A) from y ⊗ₜ[A] x))

private lemma tsecT_res {W' : X.Opens} (j : W' ≤ W) (p q i : ℤ) (h : p + q = i) (s : Γ(K.X p, W))
    (t : Γ(L.X q, W)) : ((TX K L).X i).presheaf.map (homOfLE j).op (tsecT K L W p q i h s t) =
      tsecT K L W' p q i h ((K.X p).presheaf.map (homOfLE j).op s)
        ((L.X q).presheaf.map (homOfLE j).op t) := by
  have h1 := congr($((ιMapBifunctor K L (curriedTensor X.Modules) (ComplexShape.up ℤ) p q i
    h).mapPresheaf.naturality (homOfLE j).op) (Scheme.Modules.tensorSections s t))
  refine h1.symm.trans ?_
  exact congrArg ((ιMapBifunctor K L (curriedTensor X.Modules) (ComplexShape.up ℤ) p q i h).app W')
    (Scheme.Modules.map_homOfLE_tensorSections j s t)

end Elements

section Cancel

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

/-- The comparison of tensor products over two rings. -/
private def cancel₀ (N : ModuleCat.{u} A) (M : ModuleCat.{u} B) :
    N ⊗ (ModuleCat.restrictScalars φ.hom).obj M ⟶
      (ModuleCat.restrictScalars φ.hom).obj ((ModuleCat.extendScalars φ.hom).obj N ⊗ M) :=
  ModuleCat.ofHom (X := N ⊗[A] (ModuleCat.restrictScalars φ.hom).obj M)
    (Y := (ModuleCat.restrictScalars φ.hom).obj ((ModuleCat.extendScalars φ.hom).obj N ⊗ M))
    (TensorProduct.lift (LinearMap.mk₂ A
      (fun (y : N) (x : (ModuleCat.restrictScalars φ.hom).obj M) =>
        (show ((ModuleCat.extendScalars φ.hom).obj N ⊗ M : ModuleCat.{u} B) from
          oneT φ N y ⊗ₜ[B] (show M from x)))
      (fun y y' x => (congrArg (· ⊗ₜ[B] (show M from x))
        (show oneT φ N (y + y') = oneT φ N y + oneT φ N y' from
          map_add ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app N).hom y y')).trans
        (TensorProduct.add_tmul _ _ _))
      (fun a y x => (congrArg (· ⊗ₜ[B] (show M from x))
        (show oneT φ N (a • y) = φ a • oneT φ N y from
          map_smul ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app N).hom a y)).trans
        (TensorProduct.smul_tmul' (φ a) (oneT φ N y) (show M from x)).symm)
      (fun _ _ _ => TensorProduct.tmul_add _ _ _)
      (fun a y x => TensorProduct.tmul_smul (φ a) (oneT φ N y) (show M from x))))

private lemma isIso_cancel₀ (N : ModuleCat.{u} A) (M : ModuleCat.{u} B) :
    IsIso (cancel₀ φ N M) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  let _ := φ.hom.toAlgebra
  let _ : Module A M := Module.compHom M φ.hom
  have : IsScalarTower A B M := ⟨fun r s m => mul_smul (φ r) s m⟩
  let E₁ := TensorProduct.comm A N M
  let E₂ := (AlgebraTensorModule.cancelBaseChange A B B M N).symm
  let E₃ := TensorProduct.comm B M (B ⊗[A] N)
  let g : N ⊗[A] M → (B ⊗[A] N) ⊗[B] M := cancel₀ φ N M
  have hg : g = fun z => E₃ (E₂ (E₁ z)) := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' =>
      refine (map_add (cancel₀ φ N M).hom z z').trans ((congrArg₂ (· + ·) hz hz').trans ?_)
      simp only [map_add]
      rfl
    | tmul y x =>
      have h1 : E₂ (x ⊗ₜ[A] y) = x ⊗ₜ[B] ((1 : B) ⊗ₜ[A] y) := by
        rw [LinearEquiv.symm_apply_eq, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
      have h2 : E₃ (E₂ (E₁ (y ⊗ₜ[A] x))) = ((1 : B) ⊗ₜ[A] y) ⊗ₜ[B] x := by
        rw [TensorProduct.comm_tmul, h1, TensorProduct.comm_tmul]
      exact h2.symm
  change Function.Bijective g
  rw [hg]
  exact E₃.bijective.comp (E₂.bijective.comp E₁.bijective)

private lemma isBiMap_cancel (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (M : CochainComplex (ModuleCat.{u} B) ℤ) : IsBiMap (F₁ := curriedTensor (ModuleCat.{u} A))
      (F₂ := curriedTensor (ModuleCat.{u} B)) (S := ModuleCat.restrictScalars φ.hom) (K₁ := P)
      (L₁ := (resC φ).obj M) (K₂ := (extC φ).obj P) (L₂ := M)
      (fun p q => cancel₀ φ (P.X p) (M.X q)) where
  h₁ p q := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro y x
    exact congrArg (fun z : ((extC φ).obj P).X (p + 1) =>
      (show (((extC φ).obj P).X (p + 1) ⊗ M.X q : ModuleCat.{u} B) from
        z ⊗ₜ[B] (show M.X q from x)))
        (ModuleCat.ExtendScalars.map_tmul φ.hom (P.d p (p + 1)) 1 y).symm
  h₂ p q := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro y x
    rfl

/-- **Total tensor products over two rings.** -/
private def cancelT (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (M : CochainComplex (ModuleCat.{u} B) ℤ) :
    TR P ((resC φ).obj M) ⟶ (resC φ).obj (TR ((extC φ).obj P) M) :=
  tmap (F₁ := curriedTensor (ModuleCat.{u} A)) (F₂ := curriedTensor (ModuleCat.{u} B))
    (S := ModuleCat.restrictScalars φ.hom) (K₁ := P) (L₁ := (resC φ).obj M) (K₂ := (extC φ).obj P)
    (L₂ := M) (isBiMap_cancel φ P M)

private instance isIso_cancelT (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (M : CochainComplex (ModuleCat.{u} B) ℤ) : IsIso (cancelT φ P M) :=
  isIso_tmap (isBiMap_cancel φ P M) fun p q => isIso_cancel₀ φ (P.X p) (M.X q)

private lemma cancelT_tmulT (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (M : CochainComplex (ModuleCat.{u} B) ℤ) (p q i : ℤ) (h : p + q = i) (y : P.X p) (x : M.X q) :
    (cancelT φ P M).f i (tmulT P ((resC φ).obj M) p q i h y x) =
      tmulT ((extC φ).obj P) M p q i h (oneT φ (P.X p) y) x :=
  congr($(ι_tmap (F₁ := curriedTensor (ModuleCat.{u} A)) (F₂ := curriedTensor (ModuleCat.{u} B))
    (S := ModuleCat.restrictScalars φ.hom) (K₁ := P) (L₁ := (resC φ).obj M) (K₂ := (extC φ).obj P)
    (L₂ := M) (isBiMap_cancel φ P M) p q i h)
      (show (P.X p ⊗ ((resC φ).obj M).X q : ModuleCat.{u} A) from y ⊗ₜ[A] x))

end Cancel

end TensorScalars

section ProjectionSections

variable {T V : Scheme.{u}} (p : T ⟶ V) {V₀ : V.Opens}

/-- Pullback of sections, for modules over the functions on the base. -/
private def pullL {U : T.Opens} (h : U ≤ p ⁻¹ᵁ V₀) (ψ : Γ(V, V₀) ⟶ Γ(T, U))
    (hψ : ψ = p.appLE V₀ U h) : secM V₀ (𝟙 _) ⟶ Scheme.Modules.pullback p ⋙ secM U ψ where
  app F := ModuleCat.ofHom (X := SecT V₀ (𝟙 Γ(V, V₀)) F)
    (Y := SecT U ψ ((Scheme.Modules.pullback p).obj F))
    { toFun := fun x => pull p h F x
      map_add' := fun x y => map_add (pull p h F) x y
      map_smul' := fun c x => (pull_smul p h F c x).trans
        (congrArg (fun r : Γ(T, U) => r • pull p h F x) congr($hψ c).symm) }
  naturality F G f := by
    ext x
    exact (pull_naturality p h f x).symm

variable {P : CochainComplex (ModuleCat.{u} Γ(V, V₀)) ℤ} {c : CochainComplex V.Modules ℤ}
  (n : P ⟶ (secMC V₀).obj c) {I J : CochainComplex T.Modules ℤ} (γ : TX ((PC p).obj c) I ⟶ J)

/-- The pullback of a model, for modules over the functions on the base. -/
private def nU (U : T.Opens) : P ⟶ ((secM (U ⊓ p ⁻¹ᵁ V₀) (rφ (p.app V₀) U)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj ((PC p).obj c) :=
  n ≫ (NatTrans.mapHomologicalComplex (pullL p (inf_le_right : U ⊓ p ⁻¹ᵁ V₀ ≤ p ⁻¹ᵁ V₀)
    (rφ (p.app V₀) U) rfl) (ComplexShape.up ℤ)).app c

/-- The projection morphism on sections over an open subset. -/
private def αU (U : T.Opens) :
    TR P ((secC (p.app V₀) I).obj (op U)) ⟶ (secC (p.app V₀) J).obj (op U) :=
  pairC (U ⊓ p ⁻¹ᵁ V₀) (rφ (p.app V₀) U) (nU p n U) (𝟙 _) ≫
    ((secM (U ⊓ p ⁻¹ᵁ V₀) (rφ (p.app V₀) U)).mapHomologicalComplex (ComplexShape.up ℤ)).map γ

private lemma αU_tmulT (U : T.Opens) (a b i : ℤ) (h : a + b = i) (y : P.X a)
    (x : Γ(I.X b, U ⊓ p ⁻¹ᵁ V₀)) :
    (αU p n γ U).f i (tmulT P ((secC (p.app V₀) I).obj (op U)) a b i h y x) =
      (γ.f i).app (U ⊓ p ⁻¹ᵁ V₀) (tsecT ((PC p).obj c) I (U ⊓ p ⁻¹ᵁ V₀) a b i h
        (pull p inf_le_right (c.X a) (n.f a y)) x) :=
  congrArg ((γ.f i).app (U ⊓ p ⁻¹ᵁ V₀)) (pairC_tmulT (U ⊓ p ⁻¹ᵁ V₀) (rφ (p.app V₀) U) (nU p n U)
    (𝟙 _) a b i h y x)

/-- Restriction of the pullback of a section. -/
private lemma pull_restrict {U U' : T.Opens} (h : U ≤ p ⁻¹ᵁ V₀) (h' : U' ≤ p ⁻¹ᵁ V₀) (j : U' ≤ U)
    (F : V.Modules) (s : Γ(F, V₀)) :
    ((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE j).op (pull p h F s) =
      pull p h' F s :=
  (pull_res p h h' le_rfl j F s).trans
    (congrArg (pull p h' F) congr($(F.presheaf.map_id (op V₀)) s))

/-- **The projection morphism on sections.** -/
private def αpf : secC (p.app V₀) I ⋙ T₂ (curriedTensor (ModuleCat.{u} Γ(V, V₀))) P ⟶
    secC (p.app V₀) J where
  app U := αU p n γ U.unop
  naturality U U' j := by
    ext i : 1
    apply TR_hom_ext
    intro a b h y x
    let W := U.unop ⊓ p ⁻¹ᵁ V₀
    let W' := U'.unop ⊓ p ⁻¹ᵁ V₀
    have hW : W' ≤ W := inf_le_inf_right _ j.unop.le
    let x' : Γ(I.X b, W') := (I.X b).presheaf.map (homOfLE hW).op x
    let z := tsecT ((PC p).obj c) I W a b i h (pull p inf_le_right (c.X a) (n.f a y)) x
    have h1 : ((T₂ (curriedTensor (ModuleCat.{u} Γ(V, V₀))) P).map
        ((secC (p.app V₀) I).map j)).f i (tmulT P ((secC (p.app V₀) I).obj U) a b i h y x) =
        tmulT P ((secC (p.app V₀) I).obj U') a b i h y x' :=
      Tmap_tmulT (𝟙 P) ((secC (p.app V₀) I).map j) a b i h y x
    have h2 : (αU p n γ U'.unop).f i (((T₂ (curriedTensor (ModuleCat.{u} Γ(V, V₀))) P).map
        ((secC (p.app V₀) I).map j)).f i (tmulT P ((secC (p.app V₀) I).obj U) a b i h y x)) =
        (γ.f i).app W' (tsecT ((PC p).obj c) I W' a b i h
          (pull p inf_le_right (c.X a) (n.f a y)) x') :=
      (congrArg ((αU p n γ U'.unop).f i) h1).trans (αU_tmulT p n γ U'.unop a b i h y x')
    have h3 : ((secC (p.app V₀) J).map j).f i ((αU p n γ U.unop).f i
        (tmulT P ((secC (p.app V₀) I).obj U) a b i h y x)) =
        (J.X i).presheaf.map (homOfLE hW).op ((γ.f i).app W z) :=
      congrArg ((J.X i).presheaf.map (homOfLE hW).op) (αU_tmulT p n γ U.unop a b i h y x)
    refine h2.trans (Eq.trans ?_ h3.symm)
    refine Eq.trans ?_ congr($((γ.f i).mapPresheaf.naturality (homOfLE hW).op) z)
    refine congrArg ((γ.f i).app W') ?_
    refine Eq.trans ?_ (tsecT_res W hW a b i h _ _).symm
    exact congrArg (fun s => tsecT ((PC p).obj c) I W' a b i h s x')
      (pull_restrict p _ _ hW (c.X a) (n.f a y)).symm

private instance additive_T₂ (A : CommRingCat.{u}) (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    (T₂ (curriedTensor (ModuleCat.{u} A)) P).Additive where
  map_add {M M' f g} := by
    ext i : 1
    apply TR_hom_ext
    intro a b h y x
    refine (Tmap_tmulT (𝟙 P) (f + g) a b i h y x).trans ?_
    refine (tmulT_add_right a b i h y (f.f b x) (g.f b x)).trans ?_
    exact congrArg₂ (· + ·) (Tmap_tmulT (𝟙 P) f a b i h y x).symm
      (Tmap_tmulT (𝟙 P) g a b i h y x).symm

variable [Flat p] [QuasiCompact p] [QuasiSeparated p] (hV : IsAffineOpen V₀)
  (hP : Cell (GR Γ(V, V₀)) P) (hn : IsModel hV n) (hc : Cell (GG V) c)
  [I.IsKInjective] [∀ n, Injective (I.X n)] [J.IsKInjective] [∀ n, Injective (J.X n)]
  (hI : QCoh I) (hJ : QCoh J) [QuasiIso γ]

omit [QuasiCompact p] [QuasiSeparated p] in
include hP hn hc hI hJ in
private lemma quasiIso_αU {U : T.Opens} (hU : IsAffineOpen (U ⊓ p ⁻¹ᵁ V₀)) :
    QuasiIso (αU p n γ U) := by
  let W := U ⊓ p ⁻¹ᵁ V₀
  have hW : W ≤ p ⁻¹ᵁ V₀ := inf_le_right
  let φ := p.appLE V₀ W hW
  have hφ : φ.hom.Flat := p.flat_appLE hV hU hW
  let δ : TR ((extC φ).obj P) ((secMC W).obj I) ⟶ (secMC W).obj J :=
    pairC W (𝟙 _) (extM p hW n) (𝟙 _) ≫ (secMC W).map γ
  have h1 : IsModel hU δ := ((hn.pullback p hU hW hφ).tensor hU (cell_extC φ hP)
    (cell_pullback p hc) (isModel_id hU I hI)).comp_right γ
  have h2 : QuasiIso δ := h1.quasiIso (isModel_id hU J hJ) δ (𝟙 J) (by
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id])
  have h3 : QuasiIso ((resC φ).map δ) := inferInstance
  have h4 : αU p n γ U = cancelT φ P ((secMC W).obj I) ≫ (resC φ).map δ := by
    ext i : 1
    apply TR_hom_ext
    intro a b h y x
    refine (αU_tmulT p n γ U a b i h y x).trans ?_
    have h5 : δ.f i (tmulT ((extC φ).obj P) ((secMC W).obj I) a b i h (oneT φ (P.X a) y) x) =
        (γ.f i).app W (tsecT ((PC p).obj c) I W a b i h (pull p hW (c.X a) (n.f a y)) x) := by
      refine (congrArg ((γ.f i).app W) (pairC_tmulT W (𝟙 _) (extM p hW n) (𝟙 _) a b i h
        (oneT φ (P.X a) y) x)).trans ?_
      exact congrArg (fun s => (γ.f i).app W (tsecT ((PC p).obj c) I W a b i h s x))
        (extM_f_oneT p hW n a y)
    refine h5.symm.trans ?_
    exact congrArg (δ.f i) (cancelT_tmulT φ P ((secMC W).obj I) a b i h y x).symm
  rw [h4]
  exact quasiIso_comp (cancelT φ P ((secMC W).obj I)) ((resC φ).map δ)

include hP hn hc hI hJ in
/-- **The projection formula for complexes of sections.** -/
private theorem quasiIso_αpf : QuasiIso ((αpf p n γ).app (op (p ⁻¹ᵁ V₀))) := by
  refine quasiIso_of_isMV (W := p ⁻¹ᵁ V₀) ?_
    (isMV_secC _ J fun _ => FlasqueModules.flq_of_injective _) (αpf p n γ)
    (fun U hU hUW => ?_) le_rfl ?_ ?_
  · exact IsMV.comp (isMV_secC _ I fun _ => FlasqueModules.flq_of_injective _)
      (T₂ (curriedTensor (ModuleCat.{u} Γ(V, V₀))) P) fun S hS => shortExact_T₂ _ hP hS
  · exact quasiIso_αU p n γ hV hP hn hc hI hJ (by rwa [inf_eq_left.2 hUW])
  · exact QuasiCompact.isCompact_preimage _ V₀.2 hV.isCompact
  · exact p.isQuasiSeparated_preimage hV.isQuasiSeparated

end ProjectionSections

section ProjectionFormula

variable {T V : Scheme.{u}} (p : T ⟶ V)

/-- **The projection morphism.** -/
private def proj₀ (F : V.Modules) (G : T.Modules) : F ⊗ (Scheme.Modules.pushforward p).obj G ⟶
    (Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback p).obj F ⊗ G) :=
  (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _
    ((Scheme.Modules.pullbackTensorObjIso p F _).hom ≫ (Scheme.Modules.pullback p).obj F ◁
      (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app G)

/-- The counit of the adjunction between pullback and direct image, on pulled back sections. -/
private lemma counit_pull (G : T.Modules) (W : V.Opens) (t : Γ(G, p ⁻¹ᵁ W)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app G).app (p ⁻¹ᵁ W)
      (pull p le_rfl ((Scheme.Modules.pushforward p).obj G) t) = t := by
  have h1 : ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm
      (𝟙 ((Scheme.Modules.pushforward p).obj G)) =
        (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app G := by
    rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  have h2 := homEquiv_symm_pull p (𝟙 ((Scheme.Modules.pushforward p).obj G))
    (le_refl (p ⁻¹ᵁ W)) t
  rw [h1] at h2
  exact h2.trans congr($(G.presheaf.map_id _) t)

private lemma pull_le_rfl (F : V.Modules) (W : V.Opens) (s : Γ(F, W)) :
    pull p (le_refl (p ⁻¹ᵁ W)) F s =
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app W s :=
  congr($(((Scheme.Modules.pullback p).obj F).presheaf.map_id _)
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app W s))

private lemma proj₀_tensorSections (F : V.Modules) (G : T.Modules) (W : V.Opens) (s : Γ(F, W))
    (t : Γ(G, p ⁻¹ᵁ W)) : (proj₀ p F G).app W
      (Scheme.Modules.tensorSections (M := (Scheme.Modules.pushforward p).obj G) s t) =
      Scheme.Modules.tensorSections (U := p ⁻¹ᵁ W) (pull p le_rfl F s) t := by
  let G' := (Scheme.Modules.pushforward p).obj G
  let ε := (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app G
  let g := (Scheme.Modules.pullbackTensorObjIso p F G').hom ≫
    (Scheme.Modules.pullback p).obj F ◁ ε
  have h1 : proj₀ p F G = (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app (F ⊗ G') ≫
      (Scheme.Modules.pushforward p).map g :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv_unit _ _ _
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c W) h1)
    (Scheme.Modules.tensorSections (M := G') s t))
  refine h2.trans ?_
  refine (congrArg (g.app (p ⁻¹ᵁ W)) (pull_le_rfl p (F ⊗ G') W _).symm).trans ?_
  refine (congrArg (((Scheme.Modules.pullback p).obj F ◁ ε).app (p ⁻¹ᵁ W))
    (pullbackTensorObjIso_pull p (le_refl (p ⁻¹ᵁ W)) F G' s t)).trans ?_
  rw [← id_tensorHom]
  refine (Scheme.Modules.tensorHom_app_tensorSections _ _ _ _).trans ?_
  exact congrArg (Scheme.Modules.tensorSections (pull p le_rfl F s)) (counit_pull p G W t)

private lemma proj₀_naturality_left {F F' : V.Modules} (f : F ⟶ F') (G : T.Modules) :
    f ▷ (Scheme.Modules.pushforward p).obj G ≫ proj₀ p F' G = proj₀ p F G ≫
      (Scheme.Modules.pushforward p).map ((Scheme.Modules.pullback p).map f ▷ G) := by
  have h1 : (Scheme.Modules.pullback p).map (f ▷ (Scheme.Modules.pushforward p).obj G) ≫
      (Scheme.Modules.pullbackTensorObjIso p F' _).hom =
        (Scheme.Modules.pullbackTensorObjIso p F _).hom ≫ (Scheme.Modules.pullback p).map f ▷ _ :=
    (Functor.OplaxMonoidal.δ_natural_left (Scheme.Modules.pullback p) f _).symm
  rw [proj₀, proj₀, ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  refine congrArg _ ?_
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, whisker_exchange]

private lemma proj₀_naturality_right (F : V.Modules) {G G' : T.Modules} (g : G ⟶ G') :
    F ◁ (Scheme.Modules.pushforward p).map g ≫ proj₀ p F G' = proj₀ p F G ≫
      (Scheme.Modules.pushforward p).map ((Scheme.Modules.pullback p).obj F ◁ g) := by
  have h1 : (Scheme.Modules.pullback p).map (F ◁ (Scheme.Modules.pushforward p).map g) ≫
      (Scheme.Modules.pullbackTensorObjIso p F _).hom =
        (Scheme.Modules.pullbackTensorObjIso p F _).hom ≫ _ ◁ (Scheme.Modules.pullback p).map _ :=
    (Functor.OplaxMonoidal.δ_natural_right (Scheme.Modules.pullback p) F _).symm
  have h2 := (Scheme.Modules.pullbackPushforwardAdjunction p).counit.naturality g
  rw [proj₀, proj₀, ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  refine congrArg _ ?_
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun f => _ ≫ (Scheme.Modules.pullback p).obj F ◁ f) h2

variable (c : CochainComplex V.Modules ℤ) (I : CochainComplex T.Modules ℤ)

private lemma isBiMap_proj : IsBiMap (F₁ := curriedTensor V.Modules) (F₂ := curriedTensor T.Modules)
    (S := Scheme.Modules.pushforward p) (K₁ := c) (L₁ := (pushC p).obj I) (K₂ := (PC p).obj c)
    (L₂ := I) (fun a b => proj₀ p (c.X a) (I.X b)) where
  h₁ a b := proj₀_naturality_left p (c.d a (a + 1)) (I.X b)
  h₂ a b := proj₀_naturality_right p (c.X a) (I.d b (b + 1))

/-- **The projection morphism on complexes.** -/
private def projC : TX c ((pushC p).obj I) ⟶ (pushC p).obj (TX ((PC p).obj c) I) :=
  tmap (F₁ := curriedTensor V.Modules) (F₂ := curriedTensor T.Modules)
    (S := Scheme.Modules.pushforward p) (K₁ := c) (L₁ := (pushC p).obj I) (K₂ := (PC p).obj c)
    (L₂ := I) (isBiMap_proj p c I)

variable {c I} {J : CochainComplex T.Modules ℤ} (γ : TX ((PC p).obj c) I ⟶ J)

/-- The projection morphism followed by the direct image of a morphism. -/
@[no_expose]
def projγ : TX c ((pushC p).obj I) ⟶ (pushC p).obj J := projC p c I ≫ (pushC p).map γ

private lemma projγ_tsecT (W : V.Opens) (a b i : ℤ) (h : a + b = i) (s : Γ(c.X a, W))
    (t : Γ(I.X b, p ⁻¹ᵁ W)) :
    ((projγ p γ).f i).app W (tsecT c ((pushC p).obj I) W a b i h s t) =
      (γ.f i).app (p ⁻¹ᵁ W)
        (tsecT ((PC p).obj c) I (p ⁻¹ᵁ W) a b i h (pull p le_rfl (c.X a) s) t) := by
  have h1 : ιMapBifunctor c ((pushC p).obj I) (curriedTensor V.Modules) (ComplexShape.up ℤ) a b i
      h ≫ (projC p c I).f i = proj₀ p (c.X a) (I.X b) ≫ (Scheme.Modules.pushforward p).map
        (ιMapBifunctor ((PC p).obj c) I (curriedTensor T.Modules) (ComplexShape.up ℤ) a b i h) :=
    ι_tmap (isBiMap_proj p c I) a b i h
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c W) h1)
    (Scheme.Modules.tensorSections (M := (Scheme.Modules.pushforward p).obj (I.X b)) s t))
  refine (congrArg ((γ.f i).app (p ⁻¹ᵁ W)) h2).trans ?_
  exact congrArg (fun z => (γ.f i).app (p ⁻¹ᵁ W) ((ιMapBifunctor ((PC p).obj c) I
    (curriedTensor T.Modules) (ComplexShape.up ℤ) a b i h).app (p ⁻¹ᵁ W) z))
      (proj₀_tensorSections p (c.X a) (I.X b) W s t)

/-- The sections of a direct image over an open subset, in two descriptions. -/
private def resPush (V₀ : V.Opens) (I : CochainComplex T.Modules ℤ) :
    (secMC V₀).obj ((pushC p).obj I) ⟶ (secC (p.app V₀) I).obj (op (p ⁻¹ᵁ V₀)) :=
  (NatTrans.mapHomologicalComplex (resEq p V₀ (inf_idem (p ⁻¹ᵁ V₀)) (rφ (p.app V₀) (p ⁻¹ᵁ V₀)) rfl)
    (ComplexShape.up ℤ)).app I

private instance isIso_resPush (V₀ : V.Opens) (I : CochainComplex T.Modules ℤ) :
    IsIso (resPush p V₀ I) := by
  have := isIso_resEq p V₀ (inf_idem (p ⁻¹ᵁ V₀)) (rφ (p.app V₀) (p ⁻¹ᵁ V₀)) rfl
  exact inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex
    (asIso (resEq p V₀ (inf_idem (p ⁻¹ᵁ V₀)) (rφ (p.app V₀) (p ⁻¹ᵁ V₀)) rfl))
      (ComplexShape.up ℤ)).hom.app I))

private lemma resPush_comp {V₀ : V.Opens} {P : CochainComplex (ModuleCat.{u} Γ(V, V₀)) ℤ}
    (n : P ⟶ (secMC V₀).obj c) :
    (T₂ (curriedTensor (ModuleCat.{u} Γ(V, V₀))) P).map (resPush p V₀ I) ≫
        αU p n γ (p ⁻¹ᵁ V₀) =
      (pairC V₀ (𝟙 _) n (𝟙 ((secMC V₀).obj ((pushC p).obj I))) ≫
        (secMC V₀).map (projγ p γ)) ≫ resPush p V₀ J := by
  ext i : 1
  apply TR_hom_ext
  intro a b h y x
  let W := p ⁻¹ᵁ V₀
  have e : W ⊓ W ≤ W := (inf_idem W).le
  let x' : Γ(I.X b, W ⊓ W) := (I.X b).presheaf.map (homOfLE e).op x
  let z := tsecT ((PC p).obj c) I W a b i h (pull p le_rfl (c.X a) (n.f a y)) x
  have h1 : (αU p n γ W).f i (((T₂ (curriedTensor (ModuleCat.{u} Γ(V, V₀))) P).map
      (resPush p V₀ I)).f i (tmulT P ((secMC V₀).obj ((pushC p).obj I)) a b i h y x)) =
      (γ.f i).app (W ⊓ W) (tsecT ((PC p).obj c) I (W ⊓ W) a b i h
        (pull p inf_le_right (c.X a) (n.f a y)) x') :=
    (congrArg ((αU p n γ W).f i) (Tmap_tmulT (𝟙 P) (resPush p V₀ I) a b i h y x)).trans
      (αU_tmulT p n γ W a b i h y x')
  have h2 : ((pairC V₀ (𝟙 _) n (𝟙 ((secMC V₀).obj ((pushC p).obj I))) ≫
      (secMC V₀).map (projγ p γ)) ≫ resPush p V₀ J).f i
        (tmulT P ((secMC V₀).obj ((pushC p).obj I)) a b i h y x) =
      (J.X i).presheaf.map (homOfLE e).op ((γ.f i).app W z) := by
    refine congrArg ((J.X i).presheaf.map (homOfLE e).op) ?_
    refine (congrArg (((projγ p γ).f i).app V₀) (pairC_tmulT V₀ (𝟙 _) n
      (𝟙 ((secMC V₀).obj ((pushC p).obj I))) a b i h y x)).trans ?_
    exact projγ_tsecT p γ V₀ a b i h (n.f a y) x
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Eq.trans ?_ congr($((γ.f i).mapPresheaf.naturality (homOfLE e).op) z)
  refine congrArg ((γ.f i).app (W ⊓ W)) ?_
  refine Eq.trans ?_ (tsecT_res W e a b i h _ _).symm
  exact congrArg (fun s => tsecT ((PC p).obj c) I (W ⊓ W) a b i h s x')
    (pull_restrict p _ _ e (c.X a) (n.f a y)).symm

variable [Flat p] [QuasiCompact p] [QuasiSeparated p] (hc : HasCellModels c)
  [I.IsKInjective] [∀ n, Injective (I.X n)] [J.IsKInjective] [∀ n, Injective (J.X n)]
  (hI : QCoh I) (hJ : QCoh J) [QuasiIso γ]

include hc hI hJ in
/-- `projγ p γ` is a quasi-isomorphism for `p` flat qcqs, `c`, `I`, `J`, `γ` as in the overview. -/
theorem quasiIso_projγ : QuasiIso (projγ p γ) := by
  apply quasiIso_of_chart
  intro y
  obtain ⟨_, ⟨V₀, hV, rfl⟩, hy, -⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  obtain ⟨P, n, hP, hn⟩ := hc.exists_model hV
  refine ⟨V₀, hV, hy, ?_⟩
  let u := pairC V₀ (𝟙 _) n (𝟙 ((secMC V₀).obj ((pushC p).obj I))) ≫ (secMC V₀).map (projγ p γ)
  have h1 : IsModel hV (pairC V₀ (𝟙 _) n (𝟙 ((secMC V₀).obj ((pushC p).obj I)))) :=
    hn.tensor hV hP hc.cell (isModel_push p hV I hI)
  have h2 : QuasiIso (αU p n γ (p ⁻¹ᵁ V₀)) := quasiIso_αpf p n γ hV hP hn hc.cell hI hJ
  have h3 : QuasiIso (u ≫ resPush p V₀ J) := by
    rw [← resPush_comp]
    have h5 : QuasiIso ((T₂ (curriedTensor (ModuleCat.{u} Γ(V, V₀))) P).map (resPush p V₀ I)) := by
      infer_instance
    exact @quasiIso_comp _ _ _ _ _ _ _ _ ((T₂ (curriedTensor (ModuleCat.{u} Γ(V, V₀))) P).map
      (resPush p V₀ I)) (αU p n γ (p ⁻¹ᵁ V₀)) _ _ _ h5 h2
  have h4 : QuasiIso u := quasiIso_of_comp_right u (resPush p V₀ J)
  exact h1.quasiIso_chart (isModel_push p hV J hJ) u (projγ p γ) (Category.comp_id _)

end ProjectionFormula

section Naturality

section Projection

variable {T V : Scheme.{u}} (p : T ⟶ V) {c c' : CochainComplex V.Modules ℤ}
  {I I' : CochainComplex T.Modules ℤ}

/-- The projection morphism on complexes is natural. -/
private lemma projC_naturality (a : c ⟶ c') (b : I ⟶ I') :
    Tmap (curriedTensor V.Modules) a ((pushC p).map b) ≫ projC p c' I' =
      projC p c I ≫ (pushC p).map (Tmap (curriedTensor T.Modules) ((PC p).map a) b) := by
  refine tmap_naturality (isBiMap_proj p c I) (isBiMap_proj p c' I') a ((pushC p).map b)
    ((PC p).map a) b fun x y => ?_
  have h1 := proj₀_naturality_left p (a.f x) (I.X y)
  have h2 := proj₀_naturality_right p (c'.X x) (b.f y)
  refine (congrArg (_ ≫ ·) h2).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans ?_)))
  exact congrArg (proj₀ p (c.X x) (I.X y) ≫ ·) ((Scheme.Modules.pushforward p).map_comp _ _).symm

/-- The projection morphism followed by a direct image is natural. -/
lemma projγ_naturality {J J' : CochainComplex T.Modules ℤ} (γ : TX ((PC p).obj c) I ⟶ J)
    (γ' : TX ((PC p).obj c') I' ⟶ J') (a : c ⟶ c') (b : I ⟶ I') (h : J ⟶ J')
    (w : Tmap (curriedTensor T.Modules) ((PC p).map a) b ≫ γ' = γ ≫ h) :
    Tmap (curriedTensor V.Modules) a ((pushC p).map b) ≫ projγ p γ' =
      projγ p γ ≫ (pushC p).map h := by
  rw [projγ, projγ, ← Category.assoc, projC_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, w]

end Projection

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For `f` flat, `HasCellModels c`, K-injective `I` of injectives, `QCoh I`: `QCoh (f^* c ⊗ I)`. -/
theorem qcoh_tensor_pull [Flat f] {c : CochainComplex Y.Modules ℤ} (hc : HasCellModels c)
    (I : CochainComplex X.Modules ℤ) [I.IsKInjective] [∀ n, Injective (I.X n)] (hI : QCoh I) :
    QCoh (TX ((PC f).obj c) I) := by
  apply qcoh_of_models
  intro x
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hx', hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V from hx) (f ⁻¹ᵁ V).2
  obtain ⟨P, n, hP, hn⟩ := hc.exists_model hV
  exact ⟨U, hU, hx', _, _, (hn.pullback f hU hUV (f.flat_appLE hV hU hUV)).tensor hU
    (cell_extC _ hP) (CellularPullback.cell_pullback f hc.cell) (isModel_id hU I hI)⟩

/-- **Pullbacks of quasi-coherent module sheaves are quasi-coherent.** -/
private lemma isQuasicoherent_pullback (F : Y.Modules)
    (hF : SheafOfModules.IsQuasicoherent (R := Y.ringCatSheaf) F) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) ((Scheme.Modules.pullback f).obj F) := by
  apply isQuasicoherent_of_charts
  intro x
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hx', hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V from hx) (f ⁻¹ᵁ V).2
  replace hV : IsAffineOpen V := hV
  replace hU : IsAffineOpen U := hU
  refine ⟨U, hU, hx', ?_⟩
  have h1 : qc _ ((Scheme.Modules.pullback hV.fromSpec).obj F) :=
    (tilde.functor _).essImage.prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app F)
        ((isQuasicoherent_iff F).1 hF V hV)
  exact (tilde.functor _).essImage.prop_of_iso ((swapIso hV.fromSpec
    (Spec.map (f.appLE V U hUV)) hU.fromSpec f (hV.SpecMap_appLE_fromSpec f hU hUV)).app F)
      (FlatBaseChange.qc_pullback (f.appLE V U hUV) _ h1)

/-- The pullback of complexes along a flat morphism preserves quasi-coherent cohomology. -/
lemma qcoh_pullC [Flat f] {E : CochainComplex Y.Modules ℤ} (hE : QCoh E) :
    QCoh ((PC f).obj E) := fun n =>
  (isQuasicoherent_iff _).2 fun U hU => (tilde.functor _).essImage.prop_of_iso
    ((Scheme.Modules.restrictFunctor hU.fromSpec).mapIso
      ((E.sc n).mapHomologyIso (Scheme.Modules.pullback f)).symm)
    ((isQuasicoherent_iff _).1 (isQuasicoherent_pullback f _ (hE n)) U hU)

/-- Direct images along flat morphisms of schemes preserve K-injective complexes. -/
lemma isKInjective_pushC [Flat f] (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    ((pushC f).obj I).IsKInjective where
  nonempty_homotopy_zero {K} g hK := by
    have hK' : ((PC f).obj K).Acyclic := fun i => (hK i).map (Scheme.Modules.pullback f)
    let g' := ((pullPushC f).homEquiv K I).symm g
    have h1 : g = (pullPushC f).unit.app K ≫ (pushC f).map g' :=
      (Equiv.apply_symm_apply ((pullPushC f).homEquiv K I) g).symm.trans
        ((pullPushC f).homEquiv_unit _ _ _)
    let h2 := (Scheme.Modules.pushforward f).mapHomotopy
      (CochainComplex.IsKInjective.homotopyZero g' hK')
    exact ⟨(Homotopy.ofEq h1).trans ((h2.compLeft ((pullPushC f).unit.app K)).trans
      (Homotopy.ofEq (by rw [Functor.map_zero, comp_zero])))⟩

end Pullback

end Naturality

end

end MathlibExt.AlgebraicGeometry.FourierMukai.Internal

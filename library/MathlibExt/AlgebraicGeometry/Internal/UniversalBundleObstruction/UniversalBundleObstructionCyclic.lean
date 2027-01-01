/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.UniversalBundleObstructionDescent
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.StableFamilyFibres

@[expose] public noncomputable section

/-!
# The non-norm obstruction for cyclic families of stable bundles
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles
open _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open _root_.MathlibExt.AlgebraicGeometry.StableBundleModuli
open _root_.MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)

universe u

-- The semilinear map on sections over an open subset `W` with `s ⁻¹ᵁ W = W` induced by a
-- morphism `s^* E ⟶ E`.
def semilinearSection {X : Scheme.{u}} (s : X ⟶ X) {E : X.Modules}
    (e : (Scheme.Modules.pullback s).obj E ⟶ E) (W : X.Opens) (hW : s ⁻¹ᵁ W = W)
    (m : Γ(E, W)) : Γ(E, W) :=
  E.presheaf.map (eqToHom hW.symm).op (e.app (s ⁻¹ᵁ W) (localPullback s E W m))

-- The ring endomorphism of the functions on an open subset `W` with `s ⁻¹ᵁ W = W` induced by
-- `s`.
def sectionMap {X : Scheme.{u}} (s : X ⟶ X) (W : X.Opens) (hW : s ⁻¹ᵁ W = W) :
    Γ(X, W) →+* Γ(X, W) :=
  (X.presheaf.map (eqToHom hW.symm).op).hom.comp (s.app W).hom

-- **Norms of a twisted semilinear map.** If `Φ = g • Ψ` for semilinear maps `Φ` and `Ψ` over
-- `σ`, `Ψ` fixes `m₀` and `Φ^[n] = c • _`, then `(∏ i < n, σ^[i] g) • m₀ = c • m₀`.
private theorem prod_smul_eq_of_iterate {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (σ : A →+* A) (Φ Ψ : M → M) (hΦ : ∀ (a : A) m, Φ (a • m) = σ a • Φ m) (g c : A)
    (hΦΨ : ∀ m, Φ m = g • Ψ m) (n : ℕ) (hn : ∀ m, Φ^[n] m = c • m) (m₀ : M)
    (hm₀ : Ψ m₀ = m₀) : (∏ i ∈ Finset.range n, (⇑σ)^[i] g) • m₀ = c • m₀ := by
  have key : ∀ k, Φ^[k] m₀ = (∏ i ∈ Finset.range k, (⇑σ)^[i] g) • m₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h : (∏ i ∈ Finset.range (k + 1), (⇑σ)^[i] g) =
          σ (∏ i ∈ Finset.range k, (⇑σ)^[i] g) * g := by
        rw [Finset.prod_range_succ', map_prod, Function.iterate_zero_apply]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ Function.iterate_succ_apply' _ _ _
      rw [Function.iterate_succ_apply', ih, hΦ, hΦΨ, hm₀, smul_smul, h]
  rw [← key, hn]

section Sections

variable {X Y : Scheme.{u}}

-- The composition isomorphism of pullbacks on pulled-back sections.
private theorem pullbackComp_hom_app_localPullback {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (N : Z.Modules) (U : Z.Opens) (m : Γ(N, U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app N).app (f ⁻¹ᵁ g ⁻¹ᵁ U)
      (localPullback f ((Scheme.Modules.pullback g).obj N) (g ⁻¹ᵁ U) (localPullback g N U m)) =
      localPullback (f ≫ g) N U m := by
  rw [← Scheme.Modules.PullSections.pullbackComp_inv_app_localPullback]
  change (((Scheme.Modules.pullbackComp f g).inv.app N ≫
    (Scheme.Modules.pullbackComp f g).hom.app N).app _) _ = _
  rw [← NatTrans.comp_app, Iso.inv_hom_id]
  rfl

-- The pullback isomorphism along equal morphisms on restricted pulled-back sections.
private theorem pullbackCongr_hom_app_localPullback {φ ψ : X ⟶ Y} (h : φ = ψ) (M : Y.Modules)
    (O : Y.Opens) (m : Γ(M, O)) (W : X.Opens) (hW : W ≤ φ ⁻¹ᵁ O) (hW' : W ≤ ψ ⁻¹ᵁ O) :
    ((Scheme.Modules.pullbackCongr h).hom.app M).app W
      (((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hW).op
        (localPullback φ M O m)) =
      ((Scheme.Modules.pullback ψ).obj M).presheaf.map (homOfLE hW').op
        (localPullback ψ M O m) := by
  subst h
  rfl

-- `semilinearSection` is semilinear over `sectionMap`.
private theorem semilinearSection_smul (s : X ⟶ X) {E : X.Modules}
    (e : (Scheme.Modules.pullback s).obj E ⟶ E) (W : X.Opens) (hW : s ⁻¹ᵁ W = W)
    (a : Γ(X, W)) (m : Γ(E, W)) :
    semilinearSection s e W hW (a • m) = sectionMap s W hW a • semilinearSection s e W hW m := by
  unfold semilinearSection
  rw [ModulesCohomology.localPullback_smul, Scheme.Modules.Hom.app_smul,
    Scheme.Modules.map_smul]
  rfl

-- Tensoring with the pullback of a trivial line bundle does nothing.
private def moduleTensorPullbackIso (q : X ⟶ Y) (V : X.Modules) {L : Y.Modules}
    (eL : L ≅ structureModule Y) :
    moduleTensor X V ((Scheme.Modules.pullback q).obj L) ≅ V :=
  LineBundleTensor.moduleTensorMapIso (Iso.refl V)
      ((Scheme.Modules.pullback q).mapIso eL ≪≫ pullbackStructureModuleIso q) ≪≫
    Scheme.Modules.moduleTensorIso V (structureModule X) ≪≫ (ρ_ V : _)

-- The canonical identification of the pullback along `s` of a pullback along `q`, when
-- `s ≫ q = q`, fixes the pullbacks of sections along `q`.
theorem semilinearSection_fix (s : X ⟶ X) (q : X ⟶ Y) (hsq : s ≫ q = q) (U : Y.Modules)
    (O : Y.Opens) (u : Γ(U, O)) (W : X.Opens) (hW : s ⁻¹ᵁ W = W) (hWO : W ≤ q ⁻¹ᵁ O) :
    semilinearSection s (((Scheme.Modules.pullbackComp s q).app U).hom ≫
        ((Scheme.Modules.pullbackCongr hsq).app U).hom) W hW
      (((Scheme.Modules.pullback q).obj U).presheaf.map (homOfLE hWO).op
        (localPullback q U O u)) =
      ((Scheme.Modules.pullback q).obj U).presheaf.map (homOfLE hWO).op
        (localPullback q U O u) := by
  have hsW : s ⁻¹ᵁ W ≤ (s ≫ q) ⁻¹ᵁ O := s.preimage_mono hWO
  have hsW' : s ⁻¹ᵁ W ≤ q ⁻¹ᵁ O := hsq ▸ hsW
  unfold semilinearSection
  have hr := ModulesCohomology.rs_localPullback s ((Scheme.Modules.pullback q).obj U) hWO
    (localPullback q U O u)
  unfold ModulesCohomology.rs at hr
  rw [← hr, Iso.app_hom, Iso.app_hom,
    Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply, ModulesCohomology.app_rs, ModulesCohomology.rs,
    pullbackComp_hom_app_localPullback s q U O u]
  have key := pullbackCongr_hom_app_localPullback hsq U O u (s ⁻¹ᵁ W) hsW hsW'
  erw [key]
  exact ModulesCohomology.res_res _ _ _ _ _

-- If `e = ψ ≫ β` and `β` is multiplication by a global function `g`, then the semilinear map of
-- `e` is `g` times that of `ψ`.
private theorem semilinearSection_comp_scalar (s : X ⟶ X) {E : X.Modules}
    (ψ β : (Scheme.Modules.pullback s).obj E ⟶ E) (β' : E ⟶ E) (hβ : β = ψ ≫ β')
    (g : Γ(X, ⊤)) (hg : ∀ (U : X.Opens) (m : Γ(E, U)),
      β'.app U m = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op g • m)
    (W : X.Opens) (hW : s ⁻¹ᵁ W = W) (m : Γ(E, W)) :
    semilinearSection s β W hW m =
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g • semilinearSection s ψ W hW m := by
  unfold semilinearSection
  rw [hβ, Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, hg, Scheme.Modules.map_smul,
    ModulesCohomology.res_res' _ _ (homOfLE le_top)]

-- Conjugating the morphism of a semilinear map by an isomorphism conjugates the map.
private theorem semilinearSection_conj (s : X ⟶ X) {V E : X.Modules} (α : V ≅ E)
    (c : (Scheme.Modules.pullback s).obj V ⟶ V) (W : X.Opens) (hW : s ⁻¹ᵁ W = W)
    (v : Γ(V, W)) :
    semilinearSection s ((Scheme.Modules.pullback s).map α.inv ≫ c ≫ α.hom) W hW (α.hom.app W v) =
      α.hom.app W (semilinearSection s c W hW v) := by
  unfold semilinearSection
  rw [← StableBundleModuli.Internal.localPullback_naturality, Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply, ← CategoryTheory.comp_apply (((Scheme.Modules.pullback s).map
      α.hom).app (s ⁻¹ᵁ W)), ← Scheme.Modules.Hom.comp_app, ← CategoryTheory.Functor.map_comp,
    α.hom_inv_id, CategoryTheory.Functor.map_id, Scheme.Modules.Hom.id_app,
    ConcreteCategory.id_apply,
    Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
  exact (ModulesCohomology.app_rs α.hom _ _).symm

end Sections

variable {k : Type u} [Field k] [IsAlgClosed k]

-- A cyclic stable family of rank `r` and degree `d` on a smooth proper integral curve `C` over an
-- algebraically closed field `k`: an integer `n > 1`; a `k`-scheme `T` on which every line bundle
-- is trivial, with `C × T` integral; a stable family `E` of rank `r` and degree `d` on `C × T`; an
-- endomorphism `σ` of `T` and an isomorphism `e` from the pullback of `E` along `1 × σ` to `E`; and
-- a function `c` on an open set `W` that contains the generic point and equals its preimage under
-- `1 × σ`. On every open subset of `W` equal to its preimage, the `n`-th iterate of the semilinear
-- map induced by `e` is multiplication by `c`. For the endomorphism `φ` of the function field
-- induced by `σ`, the germ of `c` is not `∏ i < n, φ^i g` for any global function `g` on `C × T`.
structure CyclicStableFamily (C : Over (Spec (.of k))) [IsProperCurve C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] (r : ℕ) (hr : 0 < r) (d : ℤ) where
  -- The order of the symmetry.
  n : ℕ
  one_lt : 1 < n
  -- The parameter scheme.
  T : Over (Spec (.of k))
  [integral : IsIntegral (prod C T).left]
  pic_trivial : ∀ L : T.left.Modules, IsLineBundle L → Nonempty (L ≅ structureModule T.left)
  -- The bundle on `C × T`.
  E : (prod C T).left.Modules
  stable : IsStableFamily C T r hr d E
  -- The endomorphism of the parameter scheme.
  σ : T ⟶ T
  -- The symmetry of the family.
  e : familyPullback C T T E σ ≅ E
  -- An open subset containing the generic point.
  W : (prod C T).left.Opens
  preimage_eq : (prod.map (𝟙 C) σ).left ⁻¹ᵁ W = W
  -- The scalar by which the iterate acts.
  c : Γ((prod C T).left, W)
  iterate_eq : ∀ (W' : (prod C T).left.Opens) (hW' : W' ≤ W)
    (h' : (prod.map (𝟙 C) σ).left ⁻¹ᵁ W' = W') (m : Γ(E, W')),
    (semilinearSection (prod.map (𝟙 C) σ).left e.hom W' h')^[n] m =
      (prod C T).left.presheaf.map (homOfLE hW').op c • m
  -- The endomorphism of the function field induced by `σ`.
  φ : (prod C T).left.functionField →+* (prod C T).left.functionField
  φ_germ : ∀ (W' : (prod C T).left.Opens) (h' : (prod.map (𝟙 C) σ).left ⁻¹ᵁ W' = W')
    (hη : genericPoint (prod C T).left ∈ W') (a : Γ((prod C T).left, W')),
    φ ((prod C T).left.presheaf.germ W' _ hη a) =
      (prod C T).left.presheaf.germ W' _ hη (sectionMap (prod.map (𝟙 C) σ).left W' h' a)
  mem : genericPoint (prod C T).left ∈ W
  -- No product of the iterates of a global function is the germ of `c`.
  noNorm : ∀ g : Γ((prod C T).left, ⊤),
    ∏ i ∈ Finset.range n, φ^[i] ((prod C T).left.presheaf.germ ⊤ (genericPoint (prod C T).left)
      trivial g) ≠ (prod C T).left.presheaf.germ W _ mem c

-- **Obstruction.** If a smooth proper integral curve over an algebraically closed field has a
-- cyclic stable family of rank `r` and degree `d`, it has no global universal stable family of rank
-- `r` and degree `d`.
theorem CyclicStableFamily.not_nonempty_globalUniversalStableFamily
    {C : Over (Spec (.of k))} [IsProperCurve C.hom] [SmoothOfRelativeDimension 1 C.hom]
    [IsIntegral C.left] {r : ℕ} {hr : 0 < r} {d : ℤ} (F : CyclicStableFamily C r hr d) :
    ¬ Nonempty (GlobalUniversalStableFamily C r hr d) := by
  classical
  rintro ⟨G⟩
  have := F.integral
  obtain ⟨f, hf, -⟩ := G.universal F.T F.E F.stable
  have hσf : F.σ ≫ f = f :=
    GlobalUniversalStableFamily.classifyingMap_invariant G F.stable F.σ F.e hf
  obtain ⟨L, hL, ⟨a0⟩⟩ := hf
  obtain ⟨eL⟩ := F.pic_trivial L hL
  let U := G.universalBundle
  let V := familyPullback C G.M F.T U f
  let a : V ≅ F.E := (moduleTensorPullbackIso _ V eL).symm ≪≫ a0
  let S1 := (prod.map (𝟙 C) F.σ).left
  let F1 := (prod.map (𝟙 C) f).left
  have hSF : S1 ≫ F1 = F1 := by
    simp only [S1, F1, ← Over.comp_left, prod.map_map, Category.comp_id, hσf]
  let can : (Scheme.Modules.pullback S1).obj V ≅ V :=
    (Scheme.Modules.pullbackComp S1 F1).app U ≪≫ (Scheme.Modules.pullbackCongr hSF).app U
  let βE : F.E ⟶ F.E := a.inv ≫ can.inv ≫ (Scheme.Modules.pullback S1).map a.hom ≫ F.e.hom
  obtain ⟨g, hg⟩ := StableBundleModuli.Internal.IsStableFamily.exists_global_scalar F.stable βE
  let ψ : (Scheme.Modules.pullback S1).obj F.E ⟶ F.E :=
    (Scheme.Modules.pullback S1).map a.inv ≫ can.hom ≫ a.hom
  have hψ : F.e.hom = ψ ≫ βE := by
    simp only [ψ, βE, Category.assoc, Iso.hom_inv_id_assoc]
    erw [← CategoryTheory.Functor.map_comp_assoc, a.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  -- a σ-stable open set where a frame of the universal bundle pulls back
  let X := (prod C F.T).left
  let η := genericPoint X
  obtain ⟨O', hO', e', he'⟩ := G.stableFamily.2.2.1.exists_basis (F1 η)
  let W' : X.Opens := F.W ⊓ F1 ⁻¹ᵁ O'
  have hW'σ : S1 ⁻¹ᵁ W' = W' := by
    change S1 ⁻¹ᵁ F.W ⊓ S1 ⁻¹ᵁ (F1 ⁻¹ᵁ O') = F.W ⊓ F1 ⁻¹ᵁ O'
    rw [F.preimage_eq]
    congr 1
    change (S1 ≫ F1) ⁻¹ᵁ O' = F1 ⁻¹ᵁ O'
    rw [hSF]
  have hηW' : η ∈ W' := TopologicalSpace.Opens.mem_inf.mpr ⟨F.mem, hO'⟩
  have hW'W : W' ≤ F.W := inf_le_left
  have hW'O : W' ≤ F1 ⁻¹ᵁ O' := inf_le_right
  -- the fixed section
  let v₀ : Γ(V, W') := V.presheaf.map (homOfLE hW'O).op (localPullback F1 U O' (e' ⟨0, hr⟩))
  let m₀ : Γ(F.E, W') := a.hom.app W' v₀
  have hfix : semilinearSection S1 ψ W' hW'σ m₀ = m₀ := by
    rw [semilinearSection_conj S1 a can.hom W' hW'σ v₀]
    congr 1
    exact semilinearSection_fix S1 F1 hSF U O' (e' ⟨0, hr⟩) W' hW'σ hW'O
  have hm₀ : m₀ ≠ 0 := by
    intro h0
    have hinv : a.inv.app W' (a.hom.app W' v₀) = v₀ := by
      rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, a.hom_inv_id,
        Scheme.Modules.Hom.id_app]
      rfl
    have hv0 : v₀ = 0 := by
      rw [← hinv]
      change a.inv.app W' m₀ = 0
      rw [h0, map_zero]
    have hVvb : IsVectorBundle V r := vb_of_iso F.stable.2.2.1 a.symm
    obtain ⟨V'', hηV'', e'', he''⟩ := hVvb.exists_basis η
    have hspan := span_germ_localPullback_eq_top_of_span F1 U η hO' e'
      (span_germ_eq_top e' he' hO')
    let bb := basisOfTopLeSpanOfCardEqFinrank _ hspan.ge
      (Module.finrank_eq_card_basis (stalkBasis e'' he'' hηV'')).symm
    have hηO : η ∈ F1 ⁻¹ᵁ O' := hO'
    have hbb : bb ⟨0, hr⟩ = V.presheaf.germ (F1 ⁻¹ᵁ O') η hηO
        (localPullback F1 U O' (e' ⟨0, hr⟩)) := Module.Basis.mk_apply _ _ _
    have hgv : V.presheaf.germ W' η hηW' v₀ = V.presheaf.germ (F1 ⁻¹ᵁ O') η hηO
        (localPullback F1 U O' (e' ⟨0, hr⟩)) := TopCat.Presheaf.germ_res_apply _ _ _ _ _
    apply bb.ne_zero ⟨0, hr⟩
    rw [hbb, ← hgv, hv0, map_zero]
    rfl
  -- the norm identity
  let gW : Γ(X, W') := X.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op g
  let cW : Γ(X, W') := X.presheaf.map (homOfLE hW'W).op F.c
  have hnorm := prod_smul_eq_of_iterate (sectionMap S1 W' hW'σ)
    (semilinearSection S1 F.e.hom W' hW'σ) (semilinearSection S1 ψ W' hW'σ)
    (semilinearSection_smul S1 F.e.hom W' hW'σ) gW cW
    (semilinearSection_comp_scalar S1 ψ F.e.hom βE hψ g hg W' hW'σ) F.n
    (F.iterate_eq W' hW'W hW'σ) m₀ hfix
  have hNc : (∏ i ∈ Finset.range F.n, (⇑(sectionMap S1 W' hW'σ))^[i] gW) = cW := by
    by_contra hne
    exact hm₀ (vb_eq_zero_of_smul_eq_zero F.stable.2.2.1 (sub_ne_zero.mpr hne)
      (by rw [sub_smul, hnorm, sub_self]))
  -- germs at the generic point
  have hiter : ∀ (i : ℕ) (b : Γ(X, W')), X.presheaf.germ W' η hηW'
      ((⇑(sectionMap S1 W' hW'σ))^[i] b) = (⇑F.φ)^[i] (X.presheaf.germ W' η hηW' b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
        F.φ_germ W' hW'σ hηW']
  let γ := X.presheaf.germ W' η hηW' gW
  have hgerm : ∏ i ∈ Finset.range F.n, (⇑F.φ)^[i] γ = X.presheaf.germ F.W η F.mem F.c := by
    have h1 := congrArg (X.presheaf.germ W' η hηW') hNc
    rw [map_prod] at h1
    simp only [hiter] at h1
    rw [h1]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hγ : γ = X.presheaf.germ ⊤ η trivial g := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  rw [hγ] at hgerm
  exact F.noNorm g hgerm

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

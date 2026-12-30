/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveTwist
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.ExtensionFrames
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundleStalks
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.StableFamilyFibres
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSaturation
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.StableBundleEndomorphisms
public import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSubsheafDegree

@[expose] public noncomputable section

/-!
# Stability under twisting down at a closed point
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
open _root_.AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} {x : X}

-- On the spectrum of a field, germs at the point are injective on the sections over any open set
-- containing it.
theorem injective_germ_residueField (N : (Spec (X.residueField x)).Modules)
    {W : (Spec (X.residueField x)).Opens} (p : Spec (X.residueField x)) (hp : p ∈ W) :
    Function.Injective (N.presheaf.germ W p hp) := fun s t h ↦
  TopCat.Presheaf.section_ext (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} _) W s t
    fun q _ ↦ by
      obtain rfl : p = q := Subsingleton.elim _ _
      exact h

-- Germs of pulled-back combinations.
theorem germ_localPullback_comb (M : X.Modules) {W : X.Opens} {m : ℕ} (e : Fin m → Γ(M, W))
    (a : Fin m → Γ(X, W)) {p : Spec (X.residueField x)}
    (hp : p ∈ X.fromSpecResidueField x ⁻¹ᵁ W) :
    ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj M).presheaf.germ _ p hp
        (localPullback (X.fromSpecResidueField x) M W (∑ i, a i • e i)) =
      ∑ i, (Spec (X.residueField x)).presheaf.germ _ p hp ((X.fromSpecResidueField x).app W (a i)) •
        ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj M).presheaf.germ _ p hp
          (localPullback (X.fromSpecResidueField x) M W (e i)) := by
  rw [StableBundleModuli.Internal.localPullback_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ModulesCohomology.localPullback_smul, Scheme.Modules.germ_smul]

-- A basis of the sections over `W` of a bundle with a frame over a larger open set restricts to
-- bases over all smaller open sets.
private theorem frame_of_basis {M : X.Modules} {V W : X.Opens} (hWV : W ≤ V) {n : ℕ}
    (γ : Fin n → Γ(M, V))
    (hγ : ∀ (W' : X.Opens) (hW' : W' ≤ V), ∃ b : Module.Basis (Fin n) Γ(X, W') Γ(M, W'),
      ∀ i, b i = M.presheaf.map (homOfLE hW').op (γ i))
    (B : Module.Basis (Fin n) Γ(X, W) Γ(M, W)) :
    ∀ (W' : X.Opens) (hW' : W' ≤ W), ∃ b : Module.Basis (Fin n) Γ(X, W') Γ(M, W'),
      ∀ i, b i = M.presheaf.map (homOfLE hW').op (B i) := by
  intro W' hW'
  obtain ⟨c', hc'⟩ := hγ W' (hW'.trans hWV)
  set v : Fin n → Γ(M, W') := fun i ↦ M.presheaf.map (homOfLE hW').op (B i)
  have hspan : Submodule.span Γ(X, W') (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← c'.span_eq, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [hc' l, ← ModulesCohomology.res_res M (homOfLE hWV) (homOfLE hW') _]
    set cl := M.presheaf.map (homOfLE hWV).op (γ l)
    rw [← B.sum_repr cl, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [Scheme.Modules.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  by_cases h : Nontrivial Γ(X, W')
  · exact ⟨basisOfTopLeSpanOfCardEqFinrank v hspan.ge (Module.finrank_eq_card_basis c').symm,
      fun i ↦ Module.Basis.mk_apply _ _ _⟩
  · have := not_nontrivial_iff_subsingleton.mp h
    have := Module.subsingleton Γ(X, W') Γ(M, W')
    exact ⟨c', fun _ ↦ Subsingleton.elim _ _⟩

open MathlibExt.AlgebraicGeometry.AffineVanishing in
-- **Frames of a sub-bundle stay independent in the fibre of the bundle.** For a short exact
-- sequence `0 → J → F → Q → 0` of vector bundles, a frame of `J` near `x` maps to linearly
-- independent vectors of the fibre of `F` at `x`.
private theorem exists_frame_independent_fibre {S : ShortComplex X.Modules} (hS : S.ShortExact)
    {t q : ℕ} (hJ : IsVectorBundle S.X₁ t) (hQ : IsVectorBundle S.X₃ q)
    (hF : IsVectorBundle S.X₂ (t + q)) (x : X) (p : Spec (X.residueField x)) :
    ∃ (V : X.Opens) (_hxV : x ∈ V) (α : Fin t → Γ(S.X₁, V)),
      (∀ (W : X.Opens) (hW : W ≤ V), ∃ b : Module.Basis (Fin t) Γ(X, W) Γ(S.X₁, W),
        ∀ i, b i = S.X₁.presheaf.map (homOfLE hW).op (α i)) ∧
      ∀ hp : p ∈ X.fromSpecResidueField x ⁻¹ᵁ V,
        LinearIndependent ((Spec (X.residueField x)).presheaf.stalk p)
          (fun i ↦ ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj S.X₂).presheaf.germ
            _ _ hp (localPullback (X.fromSpecResidueField x) S.X₂ V (S.f.app V (α i)))) := by
  classical
  set i := X.fromSpecResidueField x
  have hip : i p = x := Scheme.fromSpecResidueField_apply _ _
  obtain ⟨VJ, hxJ, α0, hα0⟩ := hJ.exists_basis x
  obtain ⟨VQ, hxQ, β0, hβ0⟩ := hQ.exists_basis x
  obtain ⟨VF, hxF, γ, hγ⟩ := hF.exists_basis x
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hxV, hVle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (VJ ⊓ VQ ⊓ VF : X.Opens) from ⟨⟨hxJ, hxQ⟩, hxF⟩) (VJ ⊓ VQ ⊓ VF).isOpen
  have hVaff : IsAffineOpen V := hVaff
  have hVJ : V ≤ VJ := fun y hy ↦ (hVle hy).1.1
  have hVQ : V ≤ VQ := fun y hy ↦ (hVle hy).1.2
  have hVF : V ≤ VF := fun y hy ↦ (hVle hy).2
  obtain ⟨bJ, hbJ⟩ := hα0 V hVJ
  obtain ⟨bQ, -⟩ := hβ0 V hVQ
  obtain ⟨B, hB⟩ := exists_basis_of_shortExact hS (vb_isQuasicoherent hJ) hVaff bJ bQ
  have hα : ∀ (W : X.Opens) (hW : W ≤ V), ∃ b : Module.Basis (Fin t) Γ(X, W) Γ(S.X₁, W),
      ∀ i, b i = S.X₁.presheaf.map (homOfLE hW).op (bJ i) := by
    intro W hW
    obtain ⟨b, hb⟩ := hα0 W (hW.trans hVJ)
    exact ⟨b, fun i ↦ by rw [hb, hbJ]; exact (ModulesCohomology.rs_rs _ _ _ _).symm⟩
  refine ⟨V, hxV, fun i ↦ bJ i, hα, fun hp ↦ ?_⟩
  have hBframe := frame_of_basis hVF γ hγ B
  have hpV : i p ∈ V := hp
  have hspan := span_germ_localPullback_eq_top_of_span i S.X₂ p hpV B
    (span_germ_eq_top B hBframe hpV)
  obtain ⟨V2, hp2, e2, he2⟩ := (vb_pullback i hF).exists_basis p
  let bb := basisOfTopLeSpanOfCardEqFinrank _ hspan.ge
    (Module.finrank_eq_card_basis (stalkBasis e2 he2 hp2)).symm
  have hli := bb.linearIndependent
  have hcomp := hli.comp (Fin.castAdd q) (Fin.castAdd_injective _ _)
  convert hcomp using 1
  funext l
  change _ = (Module.Basis.mk _ _) (Fin.castAdd q l)
  rw [Module.Basis.mk_apply, hB]

private theorem germ_localPullback_res (M : X.Modules) {U W : X.Opens} (hWU : W ≤ U) (m : Γ(M, U))
    {p : Spec (X.residueField x)} (hp : p ∈ X.fromSpecResidueField x ⁻¹ᵁ W) :
    ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj M).presheaf.germ _ p hp
        (localPullback (X.fromSpecResidueField x) M W (M.presheaf.map (homOfLE hWU).op m)) =
      ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj M).presheaf.germ _ p
        ((X.fromSpecResidueField x).preimage_mono hWU hp)
        (localPullback (X.fromSpecResidueField x) M U m) := by
  have h1 : localPullback (X.fromSpecResidueField x) M W (M.presheaf.map (homOfLE hWU).op m) =
      ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj M).presheaf.map
        (homOfLE ((X.fromSpecResidueField x).preimage_mono hWU)).op
        (localPullback (X.fromSpecResidueField x) M U m) :=
    ModulesCohomology.app_rs
      ((Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecResidueField x)).unit.app M) hWU m
  rw [h1, TopCat.Presheaf.germ_res_apply]

-- **Injectivity on fibres for sub-bundles.** In a short exact sequence `0 → J → F → Q → 0` of
-- vector bundles, a section of `J` vanishing in the fibre of `F` at `x` has vanishing image
-- in the fibre of `J`.
private theorem localPullback_eq_zero_of_fibre {S : ShortComplex X.Modules} (hS : S.ShortExact)
    {t q : ℕ} (hJ : IsVectorBundle S.X₁ t) (hQ : IsVectorBundle S.X₃ q)
    (hF : IsVectorBundle S.X₂ (t + q)) {U : X.Opens} (hxU : x ∈ U) (m : Γ(S.X₁, U))
    (h : localPullback (X.fromSpecResidueField x) S.X₂ U (S.f.app U m) = 0) :
    localPullback (X.fromSpecResidueField x) S.X₁ U m = 0 := by
  classical
  set i := X.fromSpecResidueField x
  let p : Spec (X.residueField x) := IsLocalRing.closedPoint _
  have hip : i p = x := Scheme.fromSpecResidueField_apply _ _
  obtain ⟨V, hxV, α, hα, hind⟩ := exists_frame_independent_fibre hS hJ hQ hF x p
  have hxW : x ∈ U ⊓ V := ⟨hxU, hxV⟩
  obtain ⟨b, hb⟩ := hα (U ⊓ V) inf_le_right
  set m' := S.X₁.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op m
  set a := b.repr m'
  have hm' : m' = ∑ k, a k • S.X₁.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op (α k) := by
    conv_lhs => rw [← b.sum_repr m']
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hb]
  have hpW : p ∈ i ⁻¹ᵁ (U ⊓ V) := show i p ∈ U ⊓ V by rw [hip]; exact hxW
  have hpU : p ∈ i ⁻¹ᵁ U := (i.preimage_mono inf_le_left) hpW
  have hpV : p ∈ i ⁻¹ᵁ V := (i.preimage_mono inf_le_right) hpW
  set c : Fin t → (Spec (X.residueField x)).presheaf.stalk p :=
    fun k ↦ (Spec (X.residueField x)).presheaf.germ _ p hpW (i.app (U ⊓ V) (a k))
  -- the image in the fibre of `F`
  have hF0 : ∑ k, c k • ((Scheme.Modules.pullback i).obj S.X₂).presheaf.germ _ p hpV
      (localPullback i S.X₂ V (S.f.app V (α k))) = 0 := by
    have e1 : ((Scheme.Modules.pullback i).obj S.X₂).presheaf.germ _ p hpW
        (localPullback i S.X₂ (U ⊓ V) (S.f.app (U ⊓ V) m')) = 0 := by
      rw [show S.f.app (U ⊓ V) m' = S.X₂.presheaf.map (homOfLE inf_le_left).op (S.f.app U m) from
        ModulesCohomology.app_rs S.f _ m, germ_localPullback_res, h, map_zero]
    rw [hm', map_sum] at e1
    simp only [Scheme.Modules.Hom.app_smul] at e1
    rw [germ_localPullback_comb] at e1
    rw [← e1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ModulesCohomology.app_rs S.f inf_le_right (α k), ModulesCohomology.rs,
      germ_localPullback_res]
  have hc0 : c = 0 := funext (Fintype.linearIndependent_iff.mp (hind hpV) c hF0)
  -- the image in the fibre of `J`
  refine injective_germ_residueField _ p hpU ?_
  rw [map_zero, ← germ_localPullback_res S.X₁ inf_le_left m hpW]
  change ((Scheme.Modules.pullback i).obj S.X₁).presheaf.germ _ p hpW
    (localPullback i S.X₁ (U ⊓ V) m') = 0
  rw [hm', germ_localPullback_comb]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change c k • _ = 0
  rw [hc0, Pi.zero_apply, zero_smul]

private theorem fibreMap_app (M : X.Modules) (U : X.Opens) (m : Γ(M, U)) :
    (fibreMap x M).app U m = localPullback (X.fromSpecResidueField x) M U m := rfl

-- **Fibre injectivity for sub-bundles.** In a short exact sequence `0 → J → F → Q → 0` of vector
-- bundles, a morphism to `J` whose composite to the fibre of `F` at `x` vanishes has vanishing
-- composite to the fibre of `J`.
private theorem comp_fibreMap_eq_zero {S : ShortComplex X.Modules} (hS : S.ShortExact)
    {t q : ℕ} (hJ : IsVectorBundle S.X₁ t) (hQ : IsVectorBundle S.X₃ q)
    (hF : IsVectorBundle S.X₂ (t + q)) {G : X.Modules} (φ : G ⟶ S.X₁)
    (h : φ ≫ S.f ≫ fibreMap x S.X₂ = 0) : φ ≫ fibreMap x S.X₁ = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext g
  by_cases hxU : x ∈ U
  · change (fibreMap x S.X₁).app U (φ.app U g) = 0
    rw [fibreMap_app]
    refine localPullback_eq_zero_of_fibre hS hJ hQ hF hxU _ ?_
    have := congrArg (fun χ ↦ χ.app U g) h
    exact this
  · have := subsingleton_fibreSkyscraper (F := S.X₁) hxU
    exact Subsingleton.elim _ _

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsProperCurve f] [SmoothOfRelativeDimension 1 f]

-- **Twisting down preserves stability.** On a smooth integral proper curve over an algebraically
-- closed field, let `F` be a stable vector bundle of positive rank and `x` a closed point. Then
-- `F(-x)` is stable.
theorem isStable_twistDown (hx : IsClosed ({x} : Set X)) {F : X.Modules} {r : ℕ}
    (hF : IsVectorBundle F r) (hr : 0 < r) (hst : StableBundleModuli.IsStable f F r hF hr) :
    StableBundleModuli.IsStable f (twistDown x F) r (isVectorBundle_twistDown f hx hF) hr := by
  have hX : topologicalKrullDim X ≤ 1 := (IsProperCurve.topologicalKrullDim_eq_one f).le
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  intro s hs hsr G ι hι hG _
  set i' := ι ≫ twistDownι x F
  have : Mono i' := mono_comp _ _
  obtain ⟨t, J, ι₁, κ, hι₁, hκ, hfac, htr, hGt, hJ, hcok⟩ :=
    exists_saturation f hX hF (bundleCoh hF) (bundleCoh hG) i'
  have : Nonempty X := ⟨genericPoint X⟩
  have hts : t = s := vb_rank_unique hGt hG
  subst hts
  -- the saturation `J` has smaller slope than `F`
  have hJF := hst t hs hsr J κ hκ hJ hcok
  -- `G` lies in `J(-x)`
  let S : ShortComplex X.Modules := .mk κ (cokernel.π κ) (cokernel.condition κ)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := hκ
      epi_g := inferInstanceAs (Epi (cokernel.π κ)) }
  have hrank : IsVectorBundle S.X₂ (t + (r - t)) := by
    rw [Nat.add_sub_cancel' htr]; exact hF
  have hzero : ι₁ ≫ fibreMap x J = 0 := by
    refine comp_fibreMap_eq_zero hS hJ hcok hrank ι₁ ?_
    change ι₁ ≫ κ ≫ fibreMap x F = 0
    rw [← Category.assoc, hfac, Category.assoc]
    have hc : twistDownι x F ≫ fibreMap x F = 0 := kernel.condition _
    rw [hc, comp_zero]
  let ι₂ : G ⟶ twistDown x J := kernel.lift _ ι₁ hzero
  have : Mono ι₂ := mono_of_mono_fac (kernel.lift_ι _ ι₁ hzero)
  have hdegG := bundleDegree_le_of_mono f hG (isVectorBundle_twistDown f hx hJ) ι₂
  rw [bundleDegree_twistDown f hx hJ] at hdegG
  have hdegT := bundleDegree_twistDown f hx hF
  unfold CurveVectorBundles.slope at hJF ⊢
  rw [hdegT]
  have hs' : (0 : ℚ) < t := by exact_mod_cast hs
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hdegG' : (bundleDegree f G t hG : ℚ) ≤ bundleDegree f J t hJ - t := by exact_mod_cast hdegG
  rw [div_lt_div_iff₀ hs' hr'] at hJF ⊢
  push_cast
  nlinarith

end Curve

-- The image of the lower twist vanishes in the target fibre.
private theorem twistDownι_comp_fibreMap {G F : X.Modules} (φ : G ⟶ F) :
    twistDownι x G ≫ φ ≫ fibreMap x F = 0 := by
  have hnat :=
    (Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecResidueField x)).unit.naturality φ
  let ψ : fibreSkyscraper x G ⟶ fibreSkyscraper x F :=
    (Scheme.Modules.pushforward (X.fromSpecResidueField x)).map
      ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map φ)
  have e : φ ≫ fibreMap x F = fibreMap x G ≫ ψ := hnat
  rw [e, ← Category.assoc]
  have hc : twistDownι x G ≫ fibreMap x G = 0 := kernel.condition _
  rw [hc, zero_comp]

-- The twist down of a morphism.
def twistDownMap {G F : X.Modules} (φ : G ⟶ F) : twistDown x G ⟶ twistDown x F :=
  kernel.lift _ (twistDownι x G ≫ φ) (by rw [Category.assoc]; exact twistDownι_comp_fibreMap φ)

-- The map on twists commutes with the inclusions into the original bundles.
theorem twistDownMap_ι {G F : X.Modules} (φ : G ⟶ F) :
    twistDownMap (x := x) φ ≫ twistDownι x F = twistDownι x G ≫ φ :=
  kernel.lift_ι _ _ _

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

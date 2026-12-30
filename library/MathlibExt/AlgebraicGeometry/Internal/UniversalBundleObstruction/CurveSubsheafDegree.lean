/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.SmoothCurveSubsheaf
public import MathlibExt.Topology.KrullDimensionOne

@[expose] public section

/-!
# Degrees of subsheaves of equal rank

On an integral scheme, a monomorphism between vector bundles of the same rank is an isomorphism
over a nonempty open subset. On an integral proper curve, the degree of the source is at most the
degree of the target, with equality exactly for isomorphisms.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CoherentClosure
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal
open WantedExt.AlgebraicGeometry.HermitianModels (finiteDimensional_cohomology)

universe u

-- On an integral scheme, a monomorphism between vector bundles of the same rank is bijective on
-- sections over every open subset of some nonempty open set.
private theorem exists_open_bijective_app {X : Scheme.{u}} [IsIntegral X] {F E : X.Modules} {r : ℕ}
    (hF : IsVectorBundle F r) (hE : IsVectorBundle E r) (i : F ⟶ E) [Mono i] :
    ∃ W : X.Opens, Nonempty W ∧ ∀ W' ≤ W, Function.Bijective (i.app W') := by
  classical
  obtain ⟨V₁, h₁, e, he⟩ := hF.exists_basis (genericPoint X)
  obtain ⟨V₂, h₂, e', he'⟩ := hE.exists_basis (genericPoint X)
  let V := V₁ ⊓ V₂
  have : Nonempty (V : Scheme.{u}) := ⟨⟨_, h₁, h₂⟩⟩
  obtain ⟨b, hb⟩ := he V inf_le_left
  obtain ⟨b', hb'⟩ := he' V inf_le_right
  let A := LinearMap.toMatrix b b' (appLin i V)
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv
    have h1 : appLin i V (b.equivFun.symm v) = 0 := by
      apply b'.equivFun.injective
      rw [map_zero, ← hAv]
      ext j
      simp [A, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct,
        Module.Basis.equivFun_symm_apply, map_sum, mul_comm]
    have h2 : b.equivFun.symm v = 0 :=
      SectionExt.injective_app_of_mono i V (h1.trans (map_zero (appLin i V)).symm)
    exact (LinearEquiv.map_eq_zero_iff b.equivFun.symm).mp h2
  refine ⟨X.basicOpen A.det, ?_, fun W' hW' ↦ ?_⟩
  · have : X.basicOpen A.det ≠ ⊥ := fun h ↦ hdet (by simpa using h)
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).mp this
    exact ⟨⟨x, hx⟩⟩
  · have hWV : W' ≤ V := hW'.trans (X.basicOpen_le _)
    obtain ⟨c, hc⟩ := he W' (hWV.trans inf_le_left)
    obtain ⟨c', hc'⟩ := he' W' (hWV.trans inf_le_right)
    let ρ := (X.presheaf.map (homOfLE hWV).op).hom
    have res {M : X.Modules} {V₃ : X.Opens} (h : V ≤ V₃) (t : Γ(M, V₃)) :
        M.presheaf.map (homOfLE (hWV.trans h)).op t =
          M.presheaf.map (homOfLE hWV).op (M.presheaf.map (homOfLE h).op t) := by
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl
    have key (m : Γ(E, V)) (k : Fin r) :
        c'.repr (E.presheaf.map (homOfLE hWV).op m) k = ρ (b'.repr m k) := by
      have h1 : E.presheaf.map (homOfLE hWV).op m = ∑ j, ρ (b'.repr m j) • c' j := by
        conv_lhs => rw [← b'.sum_repr m, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hc', res inf_le_right, ← hb']
        exact Scheme.Modules.map_smul E (homOfLE hWV) _ _
      rw [h1, map_sum, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    have hM : LinearMap.toMatrix c c' (appLin i W') = A.map ρ := by
      ext k j
      rw [Matrix.map_apply, LinearMap.toMatrix_apply]
      change _ = ρ (LinearMap.toMatrix b b' (appLin i V) k j)
      rw [LinearMap.toMatrix_apply, ← key]
      congr 2
      rw [hc, res inf_le_left, ← hb]
      exact ConcreteCategory.congr_hom (i.mapPresheaf.naturality (homOfLE hWV).op) (b j)
    have hu : IsUnit (LinearMap.toMatrix c c' (appLin i W')).det := by
      rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      have h1 := (X.toRingedSpace.isUnit_res_basicOpen A.det).map
        (X.presheaf.map (homOfLE hW').op).hom
      convert h1 using 1
      exact ConcreteCategory.congr_hom
        (X.presheaf.map_comp (homOfLE (X.basicOpen_le A.det)).op (homOfLE hW').op) A.det
    exact (LinearEquiv.ofIsUnitDet hu).bijective

-- Sections over two open sets that agree on the intersection glue.
private theorem exists_glue_sup {X : Scheme.{u}} (M : X.Modules) {U V T : X.Opens} (hU : U ≤ T)
    (hV : V ≤ T) (hT : T ≤ U ⊔ V) (a : Γ(M, U)) (b : Γ(M, V))
    (h : M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b) :
    ∃ c : Γ(M, T), M.presheaf.map (homOfLE hU).op c = a ∧
      M.presheaf.map (homOfLE hV).op c = b := by
  let W : Bool → X.Opens := fun i ↦ cond i U V
  let sf : ∀ i, Γ(M, W i) := fun i ↦ Bool.rec b a i
  have hW : ∀ i, W i ≤ T := fun i ↦ Bool.rec hV hU i
  have hc : TopCat.Presheaf.IsCompatible M.presheaf W sf := by
    rintro (_ | _) (_ | _)
    · rfl
    · have h' := congrArg (M.presheaf.map (homOfLE (inf_comm V U).le).op) h
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp] at h'
      exact h'.symm
    · exact h
    · rfl
  obtain ⟨c, hc, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) W T (fun i ↦ homOfLE (hW i))
    (hT.trans (sup_le (le_iSup W true) (le_iSup W false))) sf hc
  exact ⟨c, hc true, hc false⟩

-- A sheaf of modules whose sections vanish over the open subsets of an open set `W`, every subset
-- of whose complement is closed, is flasque.
private theorem flq_of_subsingleton {X : Scheme.{u}} (Q : X.Modules) (W : X.Opens)
    (hW : ∀ Z : Set X, Z ⊆ (W : Set X)ᶜ → IsClosed Z)
    (hQ : ∀ W' ≤ W, Subsingleton Γ(Q, W')) : FlasqueModules.flq X Q := by
  intro U V h s
  have hZ : IsClosed ((U : Set X) \ (W : Set X)) := hW _ (Set.sdiff_subset_compl _ _)
  let O : X.Opens := ⟨(V : Set X) ∩ ((U : Set X) \ (W : Set X))ᶜ, V.isOpen.inter hZ.isOpen_compl⟩
  have hUO : U ⊓ O ≤ W := by
    rintro x ⟨hxU, -, hx⟩
    by_contra hxW
    exact hx ⟨hxU, hxW⟩
  have := hQ _ hUO
  obtain ⟨c, hc, -⟩ := exists_glue_sup Q h (fun x hx ↦ hx.1 : O ≤ V)
    (fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · exact Or.inr ⟨hx, fun h' ↦ hxU h'.1⟩) s 0 (Subsingleton.elim _ _)
  exact ⟨c, hc⟩

-- Where a monomorphism of quasi-coherent modules is bijective on sections, its cokernel has no
-- sections.
private theorem subsingleton_cokernel_of_bijective {X : Scheme.{u}} {F E : X.Modules}
    (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F) (i : F ⟶ E) [Mono i]
    {W : X.Opens} (hW : ∀ W' ≤ W, Function.Bijective (i.app W')) {W' : X.Opens} (h : W' ≤ W) :
    Subsingleton Γ(cokernel i, W') := by
  let S : ShortComplex X.Modules := .mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  refine subsingleton_of_forall_eq 0 fun s ↦ ?_
  refine TopCat.Presheaf.section_ext
    (⟨(cokernel i).presheaf, (cokernel i).isSheaf⟩ : TopCat.Sheaf Ab.{u} X) W' _ _ fun x hx ↦ ?_
  obtain ⟨V, hV, hxV, hVW⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
  have hV : IsAffineOpen V := hV
  obtain ⟨t, ht⟩ := SectionExt.surjective_of_van hS
    (AffineVanishing.acy_of_isAffineOpen F hF hV 1 le_rfl)
    ((cokernel i).presheaf.map (homOfLE hVW).op s)
  obtain ⟨t, rfl⟩ := (hW V (hVW.trans h)).2 t
  have h0 : (cokernel i).presheaf.map (homOfLE hVW).op s = 0 := by
    rw [← ht]
    change (i ≫ cokernel.π i).app V t = 0
    rw [cokernel.condition]
    rfl
  change (cokernel i).presheaf.germ W' x hx s = (cokernel i).presheaf.germ W' x hx 0
  rw [← TopCat.Presheaf.germ_res_apply (cokernel i).presheaf (homOfLE hVW) x hxV s, h0, map_zero,
    map_zero]

-- In an irreducible noetherian sober space of dimension at most one, every subset of the
-- complement of a nonempty open set is closed.
private theorem isClosed_of_subset_compl {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    [QuasiSober T] [T0Space T] [IrreducibleSpace T] (h : topologicalKrullDim T ≤ 1) {W : Set T}
    (hW : IsOpen W) (hne : W.Nonempty) {Z : Set T} (hZ : Z ⊆ Wᶜ) : IsClosed Z := by
  have hfin : Z.Finite := (finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one h
    hW.isClosed_compl (by simpa using hne.ne_empty)).subset hZ
  rw [← Set.biUnion_of_singleton Z]
  refine hfin.isClosed_biUnion fun x hx ↦ ?_
  refine (isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one h x).resolve_right ?_
  rintro rfl
  exact hZ hx (((genericPoint_spec T).mem_open_set_iff hW).mpr (by simpa using hne))

/-- On a nonempty integral scheme, the rank of the middle term of a short exact sequence of vector
bundles is the sum of the ranks of the outer terms. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.rank_eq_add_of_shortExact
    {X : Scheme.{u}} [IsIntegral X] (S : ShortComplex X.Modules)
    (hS : S.ShortExact) {a b c : ℕ} (h₁ : IsVectorBundle S.X₁ a) (h₂ : IsVectorBundle S.X₂ b)
    (h₃ : IsVectorBundle S.X₃ c) : b = a + c := by
  obtain ⟨V₁, m₁, _, k₁⟩ := h₁.exists_basis (genericPoint X)
  obtain ⟨V₂, m₂, _, k₂⟩ := h₂.exists_basis (genericPoint X)
  obtain ⟨V₃, m₃, _, k₃⟩ := h₃.exists_basis (genericPoint X)
  obtain ⟨U, hU, hxU, hUV⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show genericPoint X ∈ V₁ ⊓ (V₂ ⊓ V₃) from ⟨m₁, m₂, m₃⟩)
  have hU : IsAffineOpen U := hU
  have : Nonempty (U : Scheme.{u}) := ⟨⟨_, hxU⟩⟩
  obtain ⟨b₁, -⟩ := k₁ U (hUV.trans inf_le_left)
  obtain ⟨b₂, -⟩ := k₂ U (hUV.trans (inf_le_right.trans inf_le_left))
  obtain ⟨b₃, -⟩ := k₃ U (hUV.trans (inf_le_right.trans inf_le_right))
  have := hS.mono_f
  have hinj : Function.Injective (appLin S.f U) := SectionExt.injective_app_of_mono S.f U
  have hsurj : Function.Surjective (appLin S.g U) := SectionExt.surjective_of_van hS
    (AffineVanishing.acy_of_isAffineOpen S.X₁ (vb_isQuasicoherent h₁) hU 1 le_rfl)
  have hex : LinearMap.range (appLin S.f U) = LinearMap.ker (appLin S.g U) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact congr($(congrArg (fun c ↦ Scheme.Modules.Hom.app c U) S.zero) y)
    · intro hx
      exact Scheme.Modules.exists_app_eq_of_shortExact hS U x hx
  have : Module.Free Γ(X, U) Γ(S.X₂, U) := .of_basis b₂
  have : Module.Free Γ(X, U) Γ(S.X₃, U) := .of_basis b₃
  have : Module.Finite Γ(X, U) Γ(S.X₂, U) := .of_basis b₂
  have e₁ := LinearMap.finrank_range_of_inj hinj
  have e₂ := (appLin S.g U).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hex, e₁, Module.finrank_eq_card_basis b₁,
    Module.finrank_eq_card_basis b₂, Module.finrank_eq_card_basis b₃] at e₂
  simp only [Fintype.card_fin] at e₂
  omega

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsProperCurve f]

include f in
-- The cokernel of a monomorphism between vector bundles of the same rank on an integral proper
-- curve is flasque.
theorem flq_cokernel {F E : X.Modules} {r : ℕ} (hF : IsVectorBundle F r)
    (hE : IsVectorBundle E r) (i : F ⟶ E) [Mono i] : FlasqueModules.flq X (cokernel i) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  obtain ⟨W, ⟨x, hx⟩, hW⟩ := exists_open_bijective_app hF hE i
  exact flq_of_subsingleton _ W
    (fun Z hZ ↦ isClosed_of_subset_compl (IsProperCurve.topologicalKrullDim_eq_one f).le W.isOpen
      ⟨x, hx⟩ hZ)
    fun _ h ↦ subsingleton_cokernel_of_bijective (vb_isQuasicoherent hF) i hW h

-- For a monomorphism between vector bundles of the same rank on an integral proper curve, the space
-- of sections of the cokernel is finite-dimensional, and its dimension is the difference of the
-- degrees.
theorem bundleDegree_eq_add_finrank_cokernel {F E : X.Modules} {r : ℕ} (hF : IsVectorBundle F r)
    (hE : IsVectorBundle E r) (i : F ⟶ E) [Mono i] :
    FiniteDimensional k (cohomology f (cokernel i) 0) ∧
      bundleDegree f E r hE = bundleDegree f F r hF +
        Module.finrank k (cohomology f (cokernel i) 0) := by
  let S : ShortComplex X.Modules := .mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have h1 : IsZero (cohomology f (cokernel i) 1) :=
    Scheme.Modules.isZero_rightDerived_one_of_flasque f _ (flq_cokernel f hF hE i)
  have hsub : Subsingleton (cohomology f (cokernel i) 1) := ModuleCat.subsingleton_of_isZero h1
  have hF' : ∀ j ≤ 1, FiniteDimensional k (cohomology f F j) :=
    fun _ hj ↦ finiteDimensional_cohomology f hF hj
  have hE' : ∀ j ≤ 1, FiniteDimensional k (cohomology f E j) :=
    fun _ hj ↦ finiteDimensional_cohomology f hE hj
  have hfin : FiniteDimensional k (cohomology f (cokernel i) 0) := by
    obtain ⟨δ, w₁, -, e₁, -⟩ := (sectionsFunctor f).exists_connecting_rightDerived S hS
    have hr := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp e₁
    have := hE' 0 zero_le_one
    have := hF' 1 le_rfl
    have hk : Module.Finite k (LinearMap.ker δ.hom) := by
      rw [← hr]
      exact Module.Finite.range (((sectionsFunctor f).rightDerived 0).map S.g).hom
    have hq : Module.Finite k (_ ⧸ LinearMap.ker δ.hom) :=
      Module.Finite.equiv δ.hom.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker δ.hom)
  refine ⟨hfin, ?_⟩
  have h := finrankEuler01_shortExact f S hS hF' hE' hfin fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  have h0 : finrankEuler01 f S.X₃ = Module.finrank k (cohomology f (cokernel i) 0) := by
    change (Module.finrank k (cohomology f (cokernel i) 0) : ℤ) -
      Module.finrank k (cohomology f (cokernel i) 1) = _
    have h2 : Module.finrank k (cohomology f (cokernel i) 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [h2, Nat.cast_zero, sub_zero]
  rw [bundleDegree_eq_finrankEuler01_sub, bundleDegree_eq_finrankEuler01_sub]
  change finrankEuler01 f S.X₂ - _ = finrankEuler01 f S.X₁ - _ + _
  rw [h, h0]
  ring

-- **Degree of a subsheaf of the same rank.** On an integral proper curve, the source of a
-- monomorphism between vector bundles of the same rank has at most the degree of the target.
theorem bundleDegree_le_of_mono {F E : X.Modules} {r : ℕ} (hF : IsVectorBundle F r)
    (hE : IsVectorBundle E r) (i : F ⟶ E) [Mono i] :
    bundleDegree f F r hF ≤ bundleDegree f E r hE := by
  rw [(bundleDegree_eq_add_finrank_cokernel f hF hE i).2]
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

-- On an integral proper curve, a monomorphism between vector bundles of the same rank and the
-- same degree is an isomorphism.
theorem isIso_of_mono_of_bundleDegree_eq {F E : X.Modules} {r : ℕ} (hF : IsVectorBundle F r)
    (hE : IsVectorBundle E r) (i : F ⟶ E) [Mono i]
    (h : bundleDegree f E r hE ≤ bundleDegree f F r hF) : IsIso i := by
  obtain ⟨hfin, heq⟩ := bundleDegree_eq_add_finrank_cokernel f hF hE i
  have h0 : Module.finrank k (cohomology f (cokernel i) 0) = 0 := by omega
  have hsub : Subsingleton (cohomology f (cokernel i) 0) := Module.finrank_zero_iff.mp h0
  have htop : Subsingleton Γ(cokernel i, ⊤) :=
    ((sectionsFunctor f).rightDerivedZeroIsoSelf.app (cokernel i)).toLinearEquiv.symm.injective
      |>.subsingleton
  have hz : IsZero (cokernel i) := by
    rw [IsZero.iff_id_eq_zero]
    ext U s
    obtain ⟨t, rfl⟩ := flq_cokernel f hF hE i (le_top : U ≤ ⊤) s
    rw [Subsingleton.elim t 0, map_zero, map_zero, map_zero]
  have : Epi i := Preadditive.epi_of_isZero_cokernel i hz
  exact isIso_of_mono_of_epi i

end Curve

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

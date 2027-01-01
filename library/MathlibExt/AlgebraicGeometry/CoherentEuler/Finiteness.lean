/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.FiniteSub

/-!
# Finiteness of coherent cohomology

* `finCoh_of_isProper`: the cohomology of a coherent sheaf on a proper scheme over a field is
  finite-dimensional in every degree and vanishes in large degrees.
* `chi_pushforward`: the direct image of a quasi-coherent sheaf along an affine morphism has the
  same Euler characteristic as the sheaf.

The finiteness theorem is classical. It is due to J.-P. Serre, *Faisceaux algébriques cohérents*,
Ann. of Math. 61 (1955), for projective varieties, and to A. Grothendieck, *Éléments de géométrie
algébrique III*, Publ. Math. IHÉS 11 (1961), Théorème (3.2.1), for proper morphisms.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries TwoChart SectionExt AffineVanishing
open LineSectionScalars (fromTop)

universe u

/-! ### Direct images -/

section Push

variable {X X' : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) (π : X' ⟶ X)

private theorem FinCoh.pushforward [IsAffineHom π] {F : X'.Modules} (hF : IsQC F)
    (h : FinCoh (π ≫ f) F) : FinCoh f ((Scheme.Modules.pushforward π).obj F) := by
  have e (n : ℕ) := (nonempty_pushforward_equiv (f := f) π F
    (fun U hU ↦ acy_of_isAffineOpen F hF.isQuasicoherent (hU.preimage π)) n).some
  obtain ⟨h₁, N, hN⟩ := h
  refine ⟨fun n ↦ ?_, N, fun n hn ↦ ?_⟩
  · have := h₁ n
    exact Module.Finite.equiv (e n).symm
  · have := hN n hn
    exact (e n).injective.subsingleton

/-- **Euler characteristic of a direct image.** Let `π : X' ⟶ X` be an affine morphism of schemes
and `f : X ⟶ Spec K` a morphism with `K` a field. Let `F` be a sheaf of modules on `X'` whose
sections over affine open subsets localize as those of a quasi-coherent sheaf (`IsQC`). Then the
Euler characteristic of the direct image `π_* F` for `f` is that of `F` for the composite
`X' ⟶ X ⟶ Spec K` (`chi`). -/
theorem chi_pushforward [IsAffineHom π] {F : X'.Modules} (hF : IsQC F) :
    chi f ((Scheme.Modules.pushforward π).obj F) = chi (π ≫ f) F :=
  finsum_congr fun n ↦ by
    rw [(nonempty_pushforward_equiv (f := f) π F
      (fun U hU ↦ acy_of_isAffineOpen F hF.isQuasicoherent (hU.preimage π)) n).some.finrank_eq]

private theorem SuppIn.pushforward {F : X'.Modules} {T : Set X'} (h : SuppIn F T) :
    SuppIn ((Scheme.Modules.pushforward π).obj F) (π '' T) := fun U hU ↦
  h (π ⁻¹ᵁ U) (Set.disjoint_left.2 fun x hx hxT ↦ Set.disjoint_left.1 hU hx ⟨x, hxT, rfl⟩)

theorem suppIn_pushforward_structureModule (i : X' ⟶ X) :
    SuppIn ((Scheme.Modules.pushforward i).obj (structureModule X')) (Set.range i) := by
  have := (suppIn_univ (structureModule X')).pushforward i
  rwa [Set.image_univ] at this

theorem isIrreducible_range [IsIntegral X'] (i : X' ⟶ X) : IsIrreducible (Set.range i) := by
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ X').image _ i.continuous.continuousOn

end Push

namespace RatSheaf

variable {X : Scheme.{u}} [IsIntegral X]

section Field

variable {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

omit [IsIntegral X] in
private theorem app_smul_hom' {F G : X.Modules} (c : K) (φ : F ⟶ G) (U : X.Opens) (s : Γ(F, U)) :
    letI := linearOf f
    (c • φ).app U s = ro (le_top : U ≤ ⊤) (globalScalarMap f c) • φ.app U s := by
  have h₁ : SchemeModuleLinear.baseRingToSections K (Over.mk f) (op U) c =
      ro (le_top : U ≤ ⊤) (globalScalarMap f c) := rfl
  rw [← h₁]
  exact φ.app_smul (SchemeModuleLinear.baseRingToSections K (Over.mk f) (op U) c) s

-- The scalar action on cohomology is the action of the multipliers.
private theorem smul_eq_act {N : RatSheaf X} (h : (κ f).range ≤ N.stab) (n : ℕ) (c : K)
    (x : H f N.sheaf n) :
    c • x = (show H f N.sheaf n from
      (⟨κ f c, h ⟨c, rfl⟩⟩ : N.stab) • (show HOn (⊤ : X.Opens) N.sheaf n from x)) := by
  let _ := linearOf f
  have h₁ : c • (𝟙 N.sheaf) = act (⟨κ f c, h ⟨c, rfl⟩⟩ : N.stab) := by
    refine hom_ext' fun U hU s ↦ ?_
    refine (congrArg (N.val hU) (app_smul_hom' f c (𝟙 N.sheaf) U s)).trans ?_
    refine (val_smul N hU _ _).trans ?_
    rw [ev_ro]
    rfl
  refine (Ext.smul_eq_comp_mk₀ (R := K) (show Ext (Zf (⊤ : X.Opens)) N.sheaf n from x)
    c).trans ?_
  rw [h₁]
  rfl

private theorem finCoh_of_fg {N : RatSheaf X} (hX : AffInf X) [CompactSpace X]
    (h : (κ f).range ≤ N.stab) (hN : N.QC) (hfg : ∀ n, FG (κ f).range N h n) :
    FinCoh f N.sheaf := by
  refine ⟨fun n ↦ ?_, hN.isQC.exists_bound hX⟩
  obtain ⟨S, hS⟩ := hfg n
  let S' : Finset (H f N.sheaf n) := S
  refine ⟨⟨S', top_le_iff.1 fun x _ ↦ ?_⟩⟩
  refine hS (Submodule.span K (S' : Set (H f N.sheaf n))).toAddSubgroup
    (Submodule.subset_span (R := K) (s := (S' : Set (H f N.sheaf n)))) ?_ x
  rintro _ ⟨c, rfl⟩ y hy
  let y' : H f N.sheaf n := y
  have hy' : c • y' ∈ Submodule.span K (S' : Set (H f N.sheaf n)) := Submodule.smul_mem _ c hy
  have h₁ := smul_eq_act f h n c y'
  exact Set.mem_of_eq_of_mem (s := (Submodule.span K (S' : Set (H f N.sheaf n)) : Set _))
    h₁.symm hy'

end Field

-- Coherence from finite generation of the sections in the function field.
private theorem isCoh_of_fgo {N : RatSheaf X} (hN : N.QC) (h : ∀ U : X.Opens, IsAffineOpen U →
    ∀ hη : genericPoint X ∈ U, FGo (ev U hη).range (N.sec U)) : IsCoh N.sheaf where
  isQC := hN.isQC
  finite U hU := by
    classical
    by_cases hη : genericPoint X ∈ U
    · obtain ⟨S, hS, hS'⟩ := h U hU hη
      let S' : Finset Γ(N.sheaf, U) := S.attach.image fun s ↦ N.mk' s.1 (hS s.2)
      refine ⟨⟨S', top_le_iff.1 fun x _ ↦ ?_⟩⟩
      let G : AddSubgroup X.functionField :=
        (Submodule.span Γ(X, U) (S' : Set Γ(N.sheaf, U))).toAddSubgroup.map (N.val hη)
      have hG : N.sec U ≤ G := by
        refine hS' G (fun s hs ↦ ⟨N.mk' s (hS hs), Submodule.subset_span (Finset.mem_coe.2
          (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩) ?_
        rintro _ ⟨a, rfl⟩ _ ⟨t, ht, rfl⟩
        exact ⟨a • t, Submodule.smul_mem _ a ht, rfl⟩
      obtain ⟨t, ht, htx⟩ := hG fun y hy ↦ N.val_mem hη x hy
      rwa [← N.val_injective hη htx]
    · have := N.subsingleton_of_notMem hη
      infer_instance

-- The support of the quotient of two subsheaves.
private theorem suppIn_cokernel_incl {N N' : RatSheaf X} (h : N ≤ N') {T : Set X}
    (hT : ∀ x ∉ T, N'.st x ≤ N.st x) : SuppIn (cokernel (incl h)) T := by
  intro U hU
  refine subsingleton_of_forall_eq 0 fun c ↦ eq_of_local fun x hx ↦ ?_
  obtain ⟨W, i, hxW, q, hq⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective
    (cokernel.π (incl h))).1 inferInstance U c x hx
  refine ⟨W, i, hxW, ?_⟩
  have hη := genericPoint_mem hxW
  let r : Γ(N.sheaf, W) := N.mk' (N'.val hη q) fun y hy ↦
    hT y (Set.disjoint_left.1 hU (i hy)) (N'.val_mem hη q hy)
  have hr : (incl h).app W r = q := N'.val_injective hη (val_incl h hη r)
  rw [rs_zero]
  refine hq.symm.trans ?_
  rw [← hr]
  exact app_cokernel_π (incl h) W r

/-! ### The structure sheaf -/

section Structure

variable {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

-- The structure sheaf as a subsheaf of the function field.
private def str : RatSheaf X := gen (κ f).range.toAddSubgroup

private theorem sec_str {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) :
    (str f).sec U = (ev U hη).range.toAddSubgroup := by
  rw [str, sec_gen hU hη]
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨a, _, ⟨c, rfl⟩, rfl⟩
    refine ⟨a * ro (le_top : U ≤ ⊤) (globalScalarMap f c), ?_⟩
    rw [map_mul, ev_ro]
    rfl
  · rintro _ ⟨a, rfl⟩
    exact AddSubgroup.subset_closure ⟨a, 1, one_mem (κ f).range, (mul_one _).symm⟩

private theorem one_mem_str (U : X.Opens) : (1 : X.functionField) ∈ (str f).sec U := fun _ hx ↦
  prodSet_le_st hx (AddSubgroup.subset_closure ⟨1, 1, one_mem (κ f).range, by
    rw [map_one, one_mul]⟩)

-- The structure sheaf is isomorphic to the corresponding subsheaf of the function field.
private def strIso : structureModule X ≅ (str f).sheaf := by
  let φ : structureModule X ⟶ (str f).sheaf := fromTop _ ((str f).mk' 1 (one_mem_str f ⊤))
  have hφ (U : X.Opens) (hη : genericPoint X ∈ U) (a : Γ(X, U)) :
      (str f).val hη (φ.app U a) = ev U hη a := by
    refine (congrArg ((str f).val hη) (fromTop_app_apply _ _ U a)).trans ?_
    exact mul_one _
  have hm : Mono φ := by
    refine Preadditive.mono_of_cancel_zero _ fun ψ hψ ↦ hom_eq_zero_of_affine _ fun U hU s ↦ ?_
    by_cases hη : genericPoint X ∈ U
    · refine ev_injective U hη ?_
      refine (hφ U hη (ψ.app U s)).symm.trans (Eq.trans ?_ (map_zero (ev U hη)).symm)
      exact (congrArg (fun θ ↦ (str f).val hη (Scheme.Modules.Hom.app θ U s)) hψ).trans
        (map_zero _)
    · have : U = ⊥ := by
        ext x
        simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hx ↦ hη (genericPoint_mem hx)
      subst this
      have := subsingleton_sections_bot (structureModule X)
      exact Subsingleton.elim _ _
  have he : Epi φ := by
    refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun U s x hx ↦ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) hx U.isOpen
    have hVU' : V ≤ U := hVU
    have hη := genericPoint_mem hxV
    have h : (str f).val hη (rs _ hVU' s) ∈ (str f).sec V := fun y hy ↦ val_mem _ hη _ hy
    rw [sec_str f hV hη] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨V, hVU', hxV, a, val_injective _ hη ((hφ V hη a).trans ha)⟩
  have : IsIso φ := isIso_of_mono_of_epi φ
  exact asIso φ

/-! ### Comparison of a coherent subsheaf with the structure sheaf -/

-- A finitely generated subsheaf containing the structure sheaf over an affine open subset agrees
-- with it over a smaller nonempty open subset.
private theorem exists_agree {N : RatSheaf X} {U : X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint X ∈ U) (hN : N.QC) (hfg : FGo (ev U hη).range (N.sec U))
    (h1 : (1 : X.functionField) ∈ N.sec U) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ ∀ x ∈ V, N.st x = (str f).st x := by
  classical
  obtain ⟨S, hS, hS'⟩ := hfg
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  have hfr := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors Γ(X, U)) S
  have hbS (s) (hs : s ∈ S) : ev U hη b.1 * s ∈ (ev U hη).range := by
    obtain ⟨a, ha⟩ := hb s hs
    refine ⟨a, ha.trans ?_⟩
    rw [Algebra.smul_def]
    rfl
  let G : AddSubgroup X.functionField :=
    (ev U hη).range.toAddSubgroup.comap (AddMonoidHom.mulLeft (ev U hη b.1))
  have hG : N.sec U ≤ G := by
    refine hS' G (fun s hs ↦ hbS s hs) ?_
    rintro a ha t ht
    change ev U hη b.1 * (a * t) ∈ (ev U hη).range
    rw [mul_left_comm]
    exact mul_mem ha ht
  have hbη : genericPoint X ∈ X.basicOpen b.1 := by
    by_contra h
    have h₁ : X.basicOpen b.1 = ⊥ := by
      ext x
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hx ↦ h (genericPoint_mem hx)
    exact nonZeroDivisors.coe_ne_zero b ((basicOpen_eq_bot_iff b.1).1 h₁)
  refine ⟨X.basicOpen b.1, hbη, fun x hx ↦ ?_⟩
  have hxU : x ∈ U := X.basicOpen_le _ hx
  refine le_antisymm (fun s hs ↦ ?_) fun s hs ↦ ?_
  · obtain ⟨u, hu, h⟩ := hN.exists_mul_mem hU hxU hs
    have h₁ : ev U (genericPoint_mem hxU) b.1 * (ev U (genericPoint_mem hxU) u * s) ∈
        (str f).sec U := by
      rw [sec_str f hU hη]
      exact hG h
    exact mem_st_of_mul hxU hu (mem_st_of_mul hxU hx (h₁ x hxU))
  · obtain ⟨u, hu, h⟩ := qc_gen.exists_mul_mem hU hxU hs
    refine mem_st_of_mul hxU hu ?_
    rw [show (gen (κ f).range.toAddSubgroup) = str f from rfl, sec_str f hU hη] at h
    obtain ⟨a, ha⟩ := h
    have h₂ : ev U (genericPoint_mem hxU) u * s = ev U (genericPoint_mem hxU) a * 1 := by
      rw [mul_one]
      exact ha.symm
    rw [h₂]
    exact N.smul_mem hxU a (h1 x hxU)

end Structure

end RatSheaf

/-! ### Finiteness -/

section Finiteness

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

theorem isSeparated_of_isProper [IsProper f] : X.IsSeparated := by
  constructor
  rw [Subsingleton.elim (terminal.from X) (f ≫ terminal.from _)]
  infer_instance

theorem affInf_of_isSeparated [X.IsSeparated] : AffInf X := fun _ _ hU hV ↦ hU.inf hV

/-- A scheme locally of finite type over a field is locally Noetherian: this is a case of
`AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian`. -/
theorem isLocallyNoetherian_of_locallyOfFiniteType [LocallyOfFiniteType f] :
    IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

/-- A scheme quasi-compact over a field is a compact space: this is a case of
`AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace`. -/
theorem compactSpace_of_quasiCompact [QuasiCompact f] : CompactSpace X :=
  QuasiCompact.compactSpace_of_compactSpace f

-- The structure sheaf of an integral closed subscheme has finite cohomology as soon as the
-- coherent sheaves with smaller support have.
private theorem finCoh_integral [IsProper f] (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i]
    [IsIntegral Z] (IH : ∀ T' : Set X, IsClosed T' → T' ⊂ Set.range i → ∀ F : X.Modules,
      IsCoh F → SuppIn F T' → FinCoh f F) :
    FinCoh f ((Scheme.Modules.pushforward i).obj (structureModule Z)) := by
  have : IsProper (i ≫ f) := inferInstance
  have := isSeparated_of_isProper (i ≫ f)
  have := isLocallyNoetherian_of_locallyOfFiniteType (i ≫ f)
  have := compactSpace_of_quasiCompact (i ≫ f)
  have hX : AffInf Z := affInf_of_isSeparated
  obtain ⟨N₀, hs₀, hq₀, hfg₀, hl₀, U, hU, hη, s, hs0, hs⟩ := RatSheaf.exists_finite_sub (i ≫ f) hX
  -- normalise so that `1` is a section over `U`
  have hs' : s⁻¹ ≠ 0 := inv_ne_zero hs0
  let N := N₀.scale s⁻¹ hs'
  have hq : N.QC := hq₀.scale _ hs'
  have hst : (κ (i ≫ f)).range ≤ N.stab := hs₀.trans (RatSheaf.stab_scale hs')
  have hl (V : Z.Opens) (hV : IsAffineOpen V) (hη : genericPoint Z ∈ V) :
      FGo (ev V hη).range (N.sec V) := by
    rw [RatSheaf.sec_scale]
    exact (hl₀ V hV hη).scale _
  have h1 : (1 : Z.functionField) ∈ N.sec U := by
    rw [RatSheaf.mem_sec_scale, inv_inv, mul_one]
    exact hs
  have hcN : IsCoh N.sheaf := RatSheaf.isCoh_of_fgo hq hl
  have hfN : FinCoh (i ≫ f) N.sheaf :=
    RatSheaf.finCoh_of_fg (i ≫ f) hX hst hq fun n ↦ (hfg₀ n).scale _
  let O := RatSheaf.str (i ≫ f)
  have hqO : O.QC := RatSheaf.qc_gen
  have hcO : IsCoh O.sheaf := isCoh_structureModule.of_iso (RatSheaf.strIso (i ≫ f))
  obtain ⟨V, hηV, hV⟩ := RatSheaf.exists_agree (i ≫ f) hU hη hq (hl U hU hη) h1
  let E := O.inf' N
  have hqE : E.QC := hqO.inf' hq
  let T : Set Z := (V : Set Z)ᶜ
  have hT : IsClosed T := V.isOpen.isClosed_compl
  have hiT : IsClosed (i '' T) := i.isClosedEmbedding.isClosedMap _ hT
  have hlt : i '' T ⊂ Set.range i := by
    refine ⟨Set.image_subset_range _ _, fun h ↦ ?_⟩
    obtain ⟨z, hz, hzη⟩ := h ⟨genericPoint Z, rfl⟩
    exact hz (i.isClosedEmbedding.injective hzη ▸ hηV)
  -- the quotients by the common subsheaf have smaller support
  have key {M : RatSheaf Z} (h : E ≤ M) (hM : IsCoh M.sheaf) (hMT : ∀ x ∈ V, M.st x ≤ E.st x) :
      ((ShortComplex.mk (RatSheaf.incl h) (cokernel.π (RatSheaf.incl h))
        (cokernel.condition _)).map (Scheme.Modules.pushforward i)).ShortExact ∧
      FinCoh f ((Scheme.Modules.pushforward i).obj (cokernel (RatSheaf.incl h))) := by
    have hS : (ShortComplex.mk (RatSheaf.incl h) (cokernel.π (RatSheaf.incl h))
        (cokernel.condition _)).ShortExact := ShortComplex.shortExact_cokernelSequence _
    refine ⟨shortExact_pushforward i hS fun W hW ↦
      acy_of_isAffineOpen _ hqE.isQC.isQuasicoherent (hW.preimage i) 1 le_rfl, ?_⟩
    have hC : IsCoh (cokernel (RatSheaf.incl h)) := IsCoh.of_X₁_X₂ hS hqE.isQC hM
    refine IH _ hiT hlt _ (hC.pushforward i) (SuppIn.pushforward i ?_)
    exact RatSheaf.suppIn_cokernel_incl h fun x hx ↦ hMT x (not_not.1 hx)
  have hO := key (M := O) (fun x _ hs ↦ hs.1) hcO fun x hx s hs ↦ ⟨hs, by rwa [hV x hx]⟩
  have hN := key (M := N) (fun x _ hs ↦ hs.2) hcN fun x hx s hs ↦ ⟨by rwa [hV x hx] at hs, hs⟩
  have hE : FinCoh f ((Scheme.Modules.pushforward i).obj E.sheaf) :=
    FinCoh.of_X₂_X₃ hN.1 (hfN.pushforward f i hcN.isQC) hN.2
  have hO' : FinCoh f ((Scheme.Modules.pushforward i).obj O.sheaf) :=
    FinCoh.of_X₁_X₃ hO.1 hE hO.2
  exact hO'.congr ((Scheme.Modules.pushforward i).mapIso (RatSheaf.strIso (i ≫ f)).symm)

/-- **Finiteness of coherent cohomology.** Let `X` be a proper scheme over a field `K` and `F` a
coherent sheaf of modules on `X` in the sense that, over every affine open subset `U`, its sections
localize as those of a quasi-coherent sheaf and are a finitely generated module over the functions
on `U` (`IsCoh`). Then the groups `Extⁿ(Zf ⊤, F)`, where `Zf ⊤` is the sheaf of modules that
represents the global sections, are finite-dimensional over `K` for every `n` and zero for all large
`n`.

Source: A. Grothendieck, *Éléments de géométrie algébrique III. Étude cohomologique des faisceaux
cohérents, première partie*, Publ. Math. IHÉS 11 (1961), Théorème (3.2.1). -/
theorem finCoh_of_isProper [IsProper f] {F : X.Modules} (hF : IsCoh F) : FinCoh f F := by
  have := isSeparated_of_isProper f
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have := compactSpace_of_quasiCompact f
  refine coherent_devissage affInf_of_isSeparated Set.univ (FinCoh f)
    (fun e h ↦ h.congr e) (fun S hS _ _ _ _ h₁ h₃ ↦ .of_X₁_X₃ hS h₁ h₃)
    (fun S hS _ _ _ _ h₂ h₃ ↦ .of_X₂_X₃ hS h₂ h₃) (fun Z i _ _ _ IH ↦ finCoh_integral f Z i IH)
    (fun F hF ↦ ?_) isClosed_univ hF (suppIn_univ F)
  have h (n : ℕ) : Subsingleton (H f F n) := H.subsingleton_of_isZero hF n
  exact ⟨fun n ↦ inferInstance, 0, fun n _ ↦ h n⟩

end Finiteness

end MathlibExt.AlgebraicGeometry.ModulesCohomology

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Extension
public import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport

/-!
# Tensor products with line bundles

Let `L` be a line bundle on a scheme.

* `tensor_frame_bijective`: a frame `s` of `L` on an open subset identifies the sections of `M` with
  those of `L ⊗ M` over smaller open subsets, by `t ↦ s ⊗ t`.
* `shortExact_twist`: tensoring with `L` keeps short exact sequences.
* `IsQC.twist`, `IsCoh.twist`, `SuppIn.twist`: tensoring with `L` keeps quasi-coherence, coherence
  and supports.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian CategoryTheory.MonoidalCategory

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries ModuleTensorPullbackSections SectionExt
open LineSectionScalars (fromTop)
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn tensorSections pullbackTensorObjIso)

universe u

variable {X : Scheme.{u}}

/-! ### Pullback of sections -/

section Pull

variable {Z : Scheme.{u}} (π : Z ⟶ X) (L : X.Modules)

theorem rs_localPullback {V U : X.Opens} (h : V ≤ U) (s : Γ(L, U)) :
    rs ((Scheme.Modules.pullback π).obj L) (π.preimage_mono h) (localPullback π L U s) =
      localPullback π L V (rs L h s) :=
  (app_rs ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app L) h s).symm

theorem localPullback_smul {U : X.Opens} (a : Γ(X, U)) (s : Γ(L, U)) :
    localPullback π L U (a • s) = π.app U a • localPullback π L U s :=
  ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app L).app_smul a s

end Pull

/-! ### Tensor products with a frame -/

section TensorSections

-- Restriction to an open subset keeps the sections over smaller open subsets.
private theorem localPullback_bijective (F : X.Modules) {U W : X.Opens} (h : W ≤ U) :
    Function.Bijective (localPullback U.ι F W) := by
  have h₁ : localPullback U.ι F W =
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app F).app (U.ι ⁻¹ᵁ W) ∘
        (locUnit U F).app W := by
    funext s
    exact (congrArg (fun θ ↦ Scheme.Modules.Hom.app θ W s)
      (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction U.ι)
        (Scheme.Modules.pullbackPushforwardAdjunction U.ι) F)).symm
  rw [h₁]
  exact (app_bijective_of_isIso _ _).comp (locUnit_bijective isClosed_univ (suppIn_univ F)
    (Set.disjoint_left.2 fun x hx hx' ↦ hx'.2 (h hx)))

variable {L M : X.Modules}

/-- Restriction commutes with tensor products of sections: this is
`AlgebraicGeometry.Scheme.Modules.map_homOfLE_tensorSections`. -/
theorem rs_tensorSections {V W : X.Opens} (h : V ≤ W) (s : Γ(L, W)) (t : Γ(M, W)) :
    rs (L ⊗ M) h (tensorSections s t) = tensorSections (rs L h s) (rs M h t) :=
  Scheme.Modules.map_homOfLE_tensorSections h s t

variable {U : X.Opens} {s : Γ(L, U)} (hs : IsFrameOn s U)
include hs

/-- Multiplication by a frame of `L` on `U` is bijective from the functions to the sections of `L`
over every open subset of `U`: this is the case `V = U` of
`AlgebraicGeometry.Scheme.Modules.IsFrameOn.bijective`. -/
theorem frame_bijective {W : X.Opens} (h : W ≤ U) :
    Function.Bijective fun g : Γ(X, W) ↦ g • rs L h s := hs.bijective h h

-- On the open subset where it is defined, a frame is an isomorphism with the structure sheaf.
private theorem exists_iso_of_frame : ∃ φ : structureModule (U : Scheme.{u}) ⟶
    (Scheme.Modules.pullback U.ι).obj L, IsIso φ ∧ ∀ (W : X.Opens) (h : W ≤ U),
      φ.app (U.ι ⁻¹ᵁ W) (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W)) =
        localPullback U.ι L W (rs L h s) := by
  have hU : (⊤ : (U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U := fun x _ ↦ x.2
  let φ := fromTop _ (rs ((Scheme.Modules.pullback U.ι).obj L) hU (localPullback U.ι L U s))
  have hφ (W : X.Opens) (h : W ≤ U) (a : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W)) :
      φ.app (U.ι ⁻¹ᵁ W) a = a • localPullback U.ι L W (rs L h s) := by
    refine (fromTop_app_apply _ _ _ a).trans ?_
    rw [rs_rs, rs_localPullback]
  refine ⟨φ, isIso_of_app_bijective φ fun V ↦ ?_, fun W h ↦ (hφ W h 1).trans (one_smul _ _)⟩
  obtain ⟨W, h, rfl⟩ : ∃ W ≤ U, V = U.ι ⁻¹ᵁ W :=
    ⟨U.ι ''ᵁ V, U.ι_image_le V, (U.ι.preimage_image_eq V).symm⟩
  have := U.ι.isIso_app W (by rwa [Scheme.Opens.opensRange_ι])
  have h₁ : Function.Bijective (U.ι.app W) := (ConcreteCategory.isIso_iff_bijective _).1 this
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  have h₂ : φ.app (U.ι ⁻¹ᵁ W) ∘ U.ι.app W =
      localPullback U.ι L W ∘ fun g : Γ(X, W) ↦ g • rs L h s := by
    funext g
    exact (hφ W h _).trans (localPullback_smul U.ι L g _).symm
  exact (congrArg Function.Bijective h₂).mpr
    ((localPullback_bijective L h).comp (frame_bijective hs h))

-- Tensoring with a frame is bijective on sections.
theorem tensor_frame_bijective {W : X.Opens} (h : W ≤ U) :
    Function.Bijective fun t : Γ(M, W) ↦ tensorSections (rs L h s) t := by
  obtain ⟨φ, _, hφ⟩ := exists_iso_of_frame hs
  let N := (Scheme.Modules.pullback U.ι).obj M
  let ψ : N ⟶ (Scheme.Modules.pullback U.ι).obj L ⊗ N := (λ_ N).inv ≫ φ ▷ N
  have : IsIso ψ := IsIso.comp_isIso' inferInstance (inferInstanceAs (IsIso (φ ▷ N)))
  have hψ (t : Γ(N, U.ι ⁻¹ᵁ W)) : ψ.app (U.ι ⁻¹ᵁ W) t =
      tensorSections (localPullback U.ι L W (rs L h s)) t := by
    let e : Γ(structureModule (U : Scheme.{u}), U.ι ⁻¹ᵁ W) :=
      (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W))
    have h₁ : (λ_ N).hom.app (U.ι ⁻¹ᵁ W) (tensorSections e t) = t :=
      (Scheme.Modules.leftUnitor_hom_app_tensorSections _ t).trans (one_smul _ t)
    have h₂ : (λ_ N).inv.app (U.ι ⁻¹ᵁ W) t = tensorSections e t :=
      (congrArg _ h₁).symm.trans
        (congrArg (fun θ ↦ Scheme.Modules.Hom.app θ _ (tensorSections e t)) (λ_ N).hom_inv_id)
    have h₃ := Scheme.Modules.tensorHom_app_tensorSections φ (𝟙 N) e t
    rw [MonoidalCategory.tensorHom_id] at h₃
    exact (congrArg _ h₂).trans (h₃.trans (congrArg (tensorSections · t) (hφ W h)))
  have h₁ : Function.Bijective (((pullbackTensorObjIso U.ι L M).hom.app (U.ι ⁻¹ᵁ W)) ∘
      localPullback U.ι (L ⊗ M) W) :=
    (app_bijective_of_isIso _ _).comp (localPullback_bijective _ h)
  refine (Function.Bijective.of_comp_iff' h₁ _).1 ?_
  have h₂ : (((pullbackTensorObjIso U.ι L M).hom.app (U.ι ⁻¹ᵁ W)) ∘
      localPullback U.ι (L ⊗ M) W) ∘ (fun t : Γ(M, W) ↦ tensorSections (rs L h s) t) =
        ψ.app (U.ι ⁻¹ᵁ W) ∘ localPullback U.ι M W := by
    funext t
    exact (Scheme.Modules.pullbackTensorObjIso_hom_app_localPullback U.ι (rs L h s) t).trans
      (hψ _).symm
  exact (congrArg Function.Bijective h₂).mpr
    ((app_bijective_of_isIso ψ _).comp (localPullback_bijective M h))

end TensorSections

theorem whiskerLeft_app {L M M' : X.Modules} (φ : M ⟶ M') {W : X.Opens} (s : Γ(L, W))
    (t : Γ(M, W)) : (L ◁ φ).app W (tensorSections s t) = tensorSections s (φ.app W t) := by
  have h := Scheme.Modules.tensorHom_app_tensorSections (𝟙 L) φ s t
  rw [MonoidalCategory.id_tensorHom] at h
  exact h

-- A line bundle has local frames.
theorem exists_frame {L : X.Modules} (hL : IsLineBundle L) (x : X) :
    ∃ (U : X.Opens) (s : Γ(L, U)), x ∈ U ∧ IsFrameOn s U := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hL x
  exact ⟨U, (Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e).imp fun _ hs ↦ ⟨hx, hs⟩⟩

/-! ### Exactness -/

section Exact

instance instPreservesZeroMorphismsTensorLeft (L : X.Modules) :
    (tensorLeft L).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_isLeftAdjoint _

variable {L : X.Modules} (hL : IsLineBundle L)
include hL

private theorem mono_whiskerLeft {F G : X.Modules} (φ : F ⟶ G) [Mono φ] : Mono (L ◁ φ) := by
  refine Preadditive.mono_of_cancel_zero _ fun ψ hψ ↦ hom_eq_zero_of_affine _ fun W _ p ↦ ?_
  refine eq_of_local fun x hx ↦ ?_
  obtain ⟨U, s, hxU, hs⟩ := exists_frame hL x
  refine ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, ?_⟩
  obtain ⟨t, ht⟩ := (tensor_frame_bijective hs (inf_le_right : W ⊓ U ≤ U)).2
    (rs (L ⊗ F) inf_le_left (ψ.app W p))
  have h₁ : (L ◁ φ).app (W ⊓ U) (rs (L ⊗ F) inf_le_left (ψ.app W p)) = 0 := by
    rw [app_rs]
    refine (congrArg (rs (L ⊗ G) inf_le_left)
      (congrArg (fun θ ↦ Scheme.Modules.Hom.app θ W p) hψ)).trans (rs_zero _ _)
  have h₂ : φ.app (W ⊓ U) t = 0 := by
    refine (tensor_frame_bijective hs (inf_le_right : W ⊓ U ≤ U)).1 ?_
    dsimp only at ht ⊢
    rw [← whiskerLeft_app, ht, h₁]
    exact (map_zero (Scheme.Modules.tensorSectionsBilin L G _ _)).symm
  have h₃ : t = 0 := injective_app_of_mono φ _ (h₂.trans (map_zero _).symm)
  rw [rs_zero, ← ht, h₃]
  exact map_zero (Scheme.Modules.tensorSectionsBilin L F _ _)

/-- **Tensoring with a line bundle is exact.** Let `L` be a line bundle on a scheme `X` and
`0 → F₁ → F₂ → F₃ → 0` a short exact sequence of sheaves of modules on `X`. Then the sequence
`0 → L ⊗ F₁ → L ⊗ F₂ → L ⊗ F₃ → 0` is short exact. -/
theorem shortExact_twist {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (tensorLeft L)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact
    { exact := hS.exact.map_of_epi_of_preservesCokernel (tensorLeft L) inferInstance inferInstance
      mono_f := mono_whiskerLeft hL S.f
      epi_g := inferInstanceAs (Epi ((tensorLeft L).map S.g)) }

end Exact

/-! ### Coherence -/

section Coherent

-- Finite generation is a local property for quasi-coherent sheaves.
private theorem IsCoh.of_local {F : X.Modules} (hF : IsQC F)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ W : X.Opens, IsAffineOpen W → W ≤ V →
      Module.Finite Γ(X, W) Γ(F, W)) : IsCoh F where
  isQC := hF
  finite U hU := by
    classical
    obtain ⟨t, ht, htP⟩ := exists_basicOpen_cover hU
      (fun V ↦ ∀ W : X.Opens, IsAffineOpen W → W ≤ V → Module.Finite Γ(X, W) Γ(F, W))
      (fun V W hWV hV W' hW' hle ↦ hV W' hW' (hle.trans hWV)) fun x _ ↦ h x
    have key (g : t) : ∃ T : Finset Γ(F, U), ∀ y : Γ(F, X.basicOpen g.1),
        y ∈ Submodule.span Γ(X, X.basicOpen g.1) (rs F (X.basicOpen_le g.1) '' T) := by
      obtain ⟨B, hB⟩ := htP g.1 g.2 _ (hU.basicOpen g.1) le_rfl
      choose n s hs using fun b : Γ(F, X.basicOpen g.1) ↦ hF.ext' hU g.1 b
      refine ⟨B.image s, fun y ↦ ?_⟩
      have hy : y ∈ Submodule.span Γ(X, X.basicOpen g.1) (B : Set Γ(F, X.basicOpen g.1)) :=
        hB ▸ Submodule.mem_top
      refine Submodule.span_le.2 (fun b hb ↦ ?_) hy
      have hu : IsUnit (ro (X.basicOpen_le g.1) g.1 ^ n b) :=
        (X.toRingedSpace.isUnit_res_basicOpen g.1).pow _
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      have h₁ : b = v • rs F (X.basicOpen_le g.1) (s b) := by
        rw [hs, smul_smul, hv, one_smul]
      rw [h₁]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨s b, Finset.mem_coe.2 (Finset.mem_image_of_mem s hb), rfl⟩)
    choose T hT using key
    let N : Submodule Γ(X, U) Γ(F, U) :=
      Submodule.span Γ(X, U) ((Finset.univ.biUnion T : Finset Γ(F, U)) : Set Γ(F, U))
    refine ⟨⟨Finset.univ.biUnion T, top_le_iff.1 fun x _ ↦ ?_⟩⟩
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem N (t : Set Γ(X, U)) ht x fun g ↦ ?_
    have claim (y : Γ(F, X.basicOpen g.1)) : ∃ (n : ℕ) (x' : Γ(F, U)), x' ∈ N ∧
        rs F (X.basicOpen_le g.1) x' = ro (X.basicOpen_le g.1) g.1 ^ n • y := by
      induction hT g y using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, rfl⟩ := hy
        exact ⟨0, s, Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_biUnion.2
          ⟨g, Finset.mem_univ _, hs⟩)), by rw [pow_zero, one_smul]⟩
      | zero => exact ⟨0, 0, N.zero_mem, by rw [rs_zero, smul_zero]⟩
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨n, a, ha, ha'⟩ := h₁
        obtain ⟨m, b, hb, hb'⟩ := h₂
        refine ⟨n + m, g.1 ^ m • a + g.1 ^ n • b, N.add_mem (N.smul_mem _ ha)
          (N.smul_mem _ hb), ?_⟩
        rw [rs_add, rs_smul, rs_smul, ha', hb', ro_pow, ro_pow, smul_smul, smul_smul, smul_add,
          pow_add, mul_comm (ro _ g.1 ^ m)]
      | smul c y _ hy =>
        obtain ⟨n, a, ha, ha'⟩ := hy
        obtain ⟨m, d, hd⟩ := isQC_structureModule.ext' hU g.1 c
        refine ⟨m + n, (show Γ(X, U) from d) • a, N.smul_mem _ ha, ?_⟩
        have hd' : ro (X.basicOpen_le g.1) (show Γ(X, U) from d) =
          ro (X.basicOpen_le g.1) g.1 ^ m * c := hd
        rw [rs_smul, hd', ha', smul_smul, smul_smul]
        congr 1
        ring
    obtain ⟨n, x', hx', h⟩ := claim (rs F (X.basicOpen_le g.1) x)
    have h₁ : rs F (X.basicOpen_le g.1) (x' - g.1 ^ n • x) = 0 := by
      rw [rs_sub, h, rs_smul, ro_pow, sub_self]
    obtain ⟨m, hm⟩ := hF.tors' hU g.1 _ h₁
    refine ⟨m + n, ?_⟩
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hm
    rw [← hm]
    exact N.smul_mem _ hx'

variable {L F : X.Modules} (hL : IsLineBundle L)
include hL

theorem IsQC.twist (hF : IsQC F) : IsQC (L ⊗ F) := by
  refine .of_local fun x ↦ ?_
  obtain ⟨U, s, hxU, hs⟩ := exists_frame hL x
  refine ⟨U, hxU, fun W hW hWU ↦ ⟨fun f y hy ↦ ?_, fun f y ↦ ?_⟩⟩
  · obtain ⟨t, rfl⟩ := (tensor_frame_bijective hs hWU).2 y
    have h₁ : rs F (X.basicOpen_le f) t = 0 := by
      refine (tensor_frame_bijective hs ((X.basicOpen_le f).trans hWU)).1 ?_
      have h₂ := (rs_tensorSections (X.basicOpen_le f) (rs L hWU s) t).symm.trans hy
      rw [rs_rs] at h₂
      exact h₂.trans (map_zero (Scheme.Modules.tensorSectionsBilin L F _ _)).symm
    obtain ⟨n, hn⟩ := hF.tors' hW f t h₁
    refine ⟨n, ?_⟩
    dsimp only
    rw [← Scheme.Modules.tensorSections_smul_right, hn]
    exact map_zero (Scheme.Modules.tensorSectionsBilin L F _ _)
  · obtain ⟨t, rfl⟩ := (tensor_frame_bijective hs ((X.basicOpen_le f).trans hWU)).2 y
    obtain ⟨n, t', ht'⟩ := hF.ext' hW f t
    refine ⟨n, tensorSections (rs L hWU s) t', ?_⟩
    dsimp only
    rw [rs_tensorSections, rs_rs, ht', Scheme.Modules.tensorSections_smul_right]

theorem IsCoh.twist (hF : IsCoh F) : IsCoh (L ⊗ F) := by
  refine .of_local (hF.isQC.twist hL) fun x ↦ ?_
  obtain ⟨U, s, hxU, hs⟩ := exists_frame hL x
  refine ⟨U, hxU, fun W hW hWU ↦ ?_⟩
  have := hF.finite W hW
  exact Module.Finite.of_surjective (Scheme.Modules.tensorSectionsBilin L F W (rs L hWU s))
    (tensor_frame_bijective hs hWU).2

theorem SuppIn.twist {T : Set X} (hF : SuppIn F T) : SuppIn (L ⊗ F) T := by
  intro W hW
  refine subsingleton_of_basis fun x hx ↦ ?_
  obtain ⟨U, s, hxU, hs⟩ := exists_frame hL x
  refine ⟨W ⊓ U, ⟨hx, hxU⟩, inf_le_left, ?_⟩
  have := hF (W ⊓ U) (hW.mono_left fun y hy ↦ hy.1)
  exact (tensor_frame_bijective hs (inf_le_right : W ⊓ U ≤ U)).2.subsingleton

end Coherent

end MathlibExt.AlgebraicGeometry.ModulesCohomology

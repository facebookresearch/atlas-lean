/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Mix

/-!
# The projection formula for line bundles

* `isIso_projMap`: for a morphism of schemes `π : Z ⟶ X`, a line bundle `L` on `X` and a sheaf of
  modules `M` on `Z`, the projection map `L ⊗ π_* M ⟶ π_* (π^* L ⊗ M)` is an isomorphism.
* `mix_pushforward`: for a closed immersion `π` of schemes over a field, the mixed difference of a
  quasi-coherent sheaf on `Z` in the restrictions of line bundles on `X` is the mixed difference of
  its direct image.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian CategoryTheory.MonoidalCategory

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries ModuleTensorPullbackSections
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn tensorSections pullbackTensorObjIso)

universe u

variable {X Z : Scheme.{u}} (π : Z ⟶ X)

/-! ### Pullback of sections -/

section Pull

variable (L : X.Modules)

variable {L}

-- A morphism out of a pullback vanishes if it kills the pullbacks of all local sections.
private theorem pullback_hom_eq_zero {G : Z.Modules} (c : (Scheme.Modules.pullback π).obj L ⟶ G)
    (h : ∀ (U : X.Opens) (s : Γ(L, U)), c.app (π ⁻¹ᵁ U) (localPullback π L U s) = 0) : c = 0 := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction π
  have h₁ : (adj.homEquiv L G) c = 0 := by
    rw [adj.homEquiv_unit]
    refine hom_eq_zero_of_affine _ fun U _ s ↦ ?_
    exact h U s
  have h₂ : (adj.homEquiv L G) 0 = 0 := by
    rw [adj.homEquiv_unit, Functor.map_zero, comp_zero]
  exact (adj.homEquiv L G).injective (h₁.trans h₂.symm)

variable {U : X.Opens} {s : Γ(L, U)} (hs : IsFrameOn s U)
include hs

-- The pullback of a frame generates the pullback.
private theorem localPullback_generates {W : Z.Opens} (hW : W ≤ π ⁻¹ᵁ U)
    (n : Γ((Scheme.Modules.pullback π).obj L, W)) {z : Z} (hz : z ∈ W) :
    ∃ (W' : Z.Opens) (h : W' ≤ W), z ∈ W' ∧ ∃ a : Γ(Z, W'),
      a • rs _ (h.trans hW) (localPullback π L U s) = rs _ h n := by
  let N := (Scheme.Modules.pullback π).obj L
  let P := π ⁻¹ᵁ U
  let σ : Γ(N, P) := localPullback π L U s
  let u : structureModule Z ⟶ loc P N := secMap σ
  let c : N ⟶ loc P (cokernel u) := locUnit P N ≫ cokernel.π u ≫ locUnit P (cokernel u)
  have hu (W : Z.Opens) (a : Γ(Z, W)) : locSec P N W (u.app W a) =
      ro (inf_le_right : P ⊓ W ≤ W) a • rs N (inf_le_left : P ⊓ W ≤ P) σ := locSec_secMap σ W a
  have hc : c = 0 := by
    refine pullback_hom_eq_zero π c fun W l ↦ locSec_injective P _ _ ?_
    rw [locSec_zero]
    let W₀ := P ⊓ π ⁻¹ᵁ W
    -- the restriction of the pulled back section is a multiple of `σ`
    obtain ⟨g, hg⟩ := (hs (inf_le_left : U ⊓ W ≤ U) inf_le_left).2 (rs L inf_le_right l)
    have h₁ : u.app W₀ (π.app (U ⊓ W) g) =
        rs (loc P N) (inf_le_right : W₀ ≤ π ⁻¹ᵁ W)
          ((locUnit P N).app (π ⁻¹ᵁ W) (localPullback π L W l)) := by
      refine locSec_injective P N _ ((hu W₀ (π.app (U ⊓ W) g)).trans ?_)
      rw [locSec_rs, locSec_unit, rs_rs]
      have h₂ := rs_localPullback π L (inf_le_right : U ⊓ W ≤ W) l
      have h₃ := localPullback_smul π L g (rs L (inf_le_left : U ⊓ W ≤ U) s)
      have h₄ : g • rs L (inf_le_left : U ⊓ W ≤ U) s = rs L inf_le_right l := hg
      rw [h₄, ← h₂, ← rs_localPullback] at h₃
      have h₅ := congrArg (rs N (inf_le_right : P ⊓ W₀ ≤ W₀)) h₃
      refine Eq.trans ?_ (h₅.symm.trans ?_)
      · refine Eq.trans ?_ (rs_smul N _ _ _).symm
        exact congrArg _ (rs_rs N _ _ _).symm
      · exact rs_rs N _ _ _
    change locSec P (cokernel u) _ ((locUnit P (cokernel u)).app _ ((cokernel.π u).app _
      ((locUnit P N).app (π ⁻¹ᵁ W) (localPullback π L W l)))) = 0
    rw [locSec_unit, ← app_rs, ← h₁]
    exact app_cokernel_π u W₀ _
  have h₁ : (cokernel.π u).app W ((locUnit P N).app W n) = 0 := by
    have h₂ : (locUnit P (cokernel u)).app W ((cokernel.π u).app W ((locUnit P N).app W n)) = 0 :=
      congrArg (fun θ ↦ Scheme.Modules.Hom.app θ W n) hc
    have h₃ := congrArg (locSec P (cokernel u) W) h₂
    rw [locSec_unit, locSec_zero] at h₃
    have h₄ := congrArg (rs (cokernel u) (le_inf hW le_rfl : W ≤ P ⊓ W)) h₃
    rwa [rs_rs, rs_self, rs_zero] at h₄
  obtain ⟨W', h, hzW', a₀, ha₀⟩ := exists_local_preimage u ((locUnit P N).app W n) h₁ z hz
  have ha₁ : ∃ a : Γ(Z, W'), u.app W' a = rs (loc P N) h ((locUnit P N).app W n) := ⟨a₀, ha₀⟩
  obtain ⟨a, ha⟩ := ha₁
  refine ⟨W', h, hzW', a, ?_⟩
  have h₂ := (hu W' a).symm.trans (congrArg (locSec P N W') ha)
  rw [locSec_rs, locSec_unit, rs_rs] at h₂
  have h₃ := congrArg (rs N (le_inf (h.trans hW) le_rfl : W' ≤ P ⊓ W')) h₂
  rw [rs_smul, rs_rs, rs_rs, ro_ro] at h₃
  have h₄ : ro (le_rfl : W' ≤ W') a = a := rs_self (structureModule Z) _ a
  rw [h₄] at h₃
  exact h₃

end Pull

/-! ### Pullback of frames -/

section Frame

-- A section which is a frame near every point is a frame.
private theorem isFrameOn_of_local {N : Z.Modules} {P : Z.Opens} (σ : Γ(N, P))
    (h : ∀ z ∈ P, ∃ (W : Z.Opens) (_ : W ≤ P), z ∈ W ∧ ∀ (W' : Z.Opens) (h' : W' ≤ P), W' ≤ W →
      Function.Bijective fun g : Γ(Z, W') ↦ g • rs N h' σ) : IsFrameOn σ P := by
  intro W hW _
  change Function.Bijective fun g : Γ(Z, W) ↦ g • rs N hW σ
  constructor
  · intro g g' hgg'
    refine eq_of_local (F := structureModule Z) fun z hz ↦ ?_
    obtain ⟨W₁, hW₁, hzW₁, hb⟩ := h z (hW hz)
    refine ⟨W ⊓ W₁, inf_le_left, ⟨hz, hzW₁⟩, ?_⟩
    refine (hb (W ⊓ W₁) (inf_le_left.trans hW) inf_le_right).1 ?_
    have h₁ := congrArg (rs N (inf_le_left : W ⊓ W₁ ≤ W)) hgg'
    dsimp only at h₁
    rw [rs_smul, rs_smul, rs_rs] at h₁
    exact h₁
  · intro n
    have key (z : W) : ∃ (W₁ : Z.Opens) (h₁ : W₁ ≤ W), z.1 ∈ W₁ ∧ ∃ g : Γ(Z, W₁),
        g • rs N (h₁.trans hW) σ = rs N h₁ n ∧ ∀ (W' : Z.Opens) (h' : W' ≤ P), W' ≤ W₁ →
          Function.Injective fun g : Γ(Z, W') ↦ g • rs N h' σ := by
      obtain ⟨W₁, hW₁, hzW₁, hb⟩ := h z (hW z.2)
      obtain ⟨g, hg⟩ := (hb (W ⊓ W₁) (inf_le_left.trans hW) inf_le_right).2 (rs N inf_le_left n)
      exact ⟨W ⊓ W₁, inf_le_left, ⟨z.2, hzW₁⟩, g, hg, fun W' h' hle ↦
        (hb W' h' (hle.trans inf_le_right)).1⟩
    choose W₁ h₁ hz g hg hinj using key
    have hcov : W ≤ ⨆ z, W₁ z := fun z hzW ↦ Opens.mem_iSup.2 ⟨⟨z, hzW⟩, hz ⟨z, hzW⟩⟩
    have hglue : ∃ g₀ : Γ(Z, W), ∀ z, ro (h₁ z) g₀ = g z :=
      exists_glue_cover (structureModule Z) W₁ h₁ hcov g fun z z' ↦ by
      refine hinj z _ ((inf_le_left.trans (h₁ z)).trans hW) inf_le_left ?_
      have e₁ := congrArg (rs N (inf_le_left : W₁ z ⊓ W₁ z' ≤ W₁ z)) (hg z)
      have e₂ := congrArg (rs N (inf_le_right : W₁ z ⊓ W₁ z' ≤ W₁ z')) (hg z')
      rw [rs_smul, rs_rs, rs_rs] at e₁ e₂
      exact e₁.trans e₂.symm
    obtain ⟨g₀, hg₀⟩ := hglue
    refine ⟨g₀, eq_of_cover N W₁ h₁ hcov fun z ↦ ?_⟩
    dsimp only
    rw [rs_smul, rs_rs, ← hg z, hg₀]

-- The pullback of a frame is a frame.
private theorem isFrameOn_localPullback {L : X.Modules} (hL : IsLineBundle L) {U : X.Opens}
    {s : Γ(L, U)} (hs : IsFrameOn s U) : IsFrameOn (localPullback π L U s) (π ⁻¹ᵁ U) := by
  refine isFrameOn_of_local _ fun z hz ↦ ?_
  let N := (Scheme.Modules.pullback π).obj L
  obtain ⟨U', τ, hzU', hτ⟩ := exists_frame (hL.pullback π) z
  let W₀ := π ⁻¹ᵁ U ⊓ U'
  obtain ⟨W, h, hzW, a, ha⟩ := localPullback_generates π hs (W := W₀) inf_le_left
    (rs N (inf_le_right : W₀ ≤ U') τ) ⟨hz, hzU'⟩
  have hWU : W ≤ U' := h.trans inf_le_right
  have hWP : W ≤ π ⁻¹ᵁ U := h.trans inf_le_left
  obtain ⟨b, hb⟩ := (frame_bijective hτ hWU).2 (rs N hWP (localPullback π L U s))
  dsimp only at hb
  have hab : a * b = 1 := by
    refine (frame_bijective hτ hWU).1 ?_
    dsimp only
    rw [mul_smul, hb, ha, one_smul, rs_rs]
  refine ⟨W, hWP, hzW, fun W' h' hle ↦ ?_⟩
  have h₁ : (fun g : Γ(Z, W') ↦ g • rs N h' (localPullback π L U s)) =
      (fun g : Γ(Z, W') ↦ g • rs N (hle.trans hWU) τ) ∘ fun g ↦ g * ro hle b := by
    funext g
    have h₂ := congrArg (rs N hle) hb
    rw [rs_smul, rs_rs, rs_rs] at h₂
    simp only [Function.comp_apply]
    rw [mul_smul, h₂]
  have hab' : ro hle a * ro hle b = 1 := by
    have h₂ := congrArg (Z.presheaf.map (homOfLE hle).op).hom hab
    rwa [map_mul, map_one] at h₂
  rw [h₁]
  refine (frame_bijective hτ (hle.trans hWU)).comp ⟨fun g g' hgg' ↦ ?_, fun g ↦ ?_⟩
  · have h₂ := congrArg (· * ro hle a) hgg'
    dsimp only at h₂
    rwa [mul_assoc, mul_assoc, mul_comm (ro hle b), hab', mul_one, mul_one] at h₂
  · exact ⟨g * ro hle a, by dsimp only; rw [mul_assoc, hab', mul_one]⟩

end Frame

/-! ### The projection formula -/

section Projection

variable (L : X.Modules) (M : Z.Modules)

-- The projection morphism.
def projMap : L ⊗ (Scheme.Modules.pushforward π).obj M ⟶
    (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj L ⊗ M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _
    ((pullbackTensorObjIso π L ((Scheme.Modules.pushforward π).obj M)).hom ≫
      (Scheme.Modules.pullback π).obj L ◁
        (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M)

private theorem projMap_app {W : X.Opens} (s : Γ(L, W))
    (t : Γ((Scheme.Modules.pushforward π).obj M, W)) :
    (projMap π L M).app W (tensorSections s t) =
      (show Γ((Scheme.Modules.pullback π).obj L ⊗ M, π ⁻¹ᵁ W) from
        tensorSections (localPullback π L W s) (show Γ(M, π ⁻¹ᵁ W) from t)) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction π
  let G := (Scheme.Modules.pushforward π).obj M
  have h₀ : projMap π L M = adj.unit.app _ ≫ (Scheme.Modules.pushforward π).map
      ((pullbackTensorObjIso π L G).hom ≫ (Scheme.Modules.pullback π).obj L ◁ adj.counit.app M) :=
    adj.homEquiv_unit _ _ _
  have h₁ : (adj.counit.app M).app (π ⁻¹ᵁ W) (localPullback π G W t) = t := by
    have h := adj.right_triangle_components M
    exact congrArg (fun θ ↦ Scheme.Modules.Hom.app θ W t) h
  rw [h₀]
  change ((Scheme.Modules.pullback π).obj L ◁ adj.counit.app M).app (π ⁻¹ᵁ W)
    ((pullbackTensorObjIso π L G).hom.app (π ⁻¹ᵁ W)
      (localPullback π (L ⊗ G) W (tensorSections s t))) = _
  rw [Scheme.Modules.pullbackTensorObjIso_hom_app_localPullback, whiskerLeft_app]
  exact congrArg (tensorSections (localPullback π L W s)) h₁

variable {L}

private theorem projMap_bijective (hL : IsLineBundle L) {U : X.Opens} {s : Γ(L, U)}
    (hs : IsFrameOn s U) {W : X.Opens} (hW : W ≤ U) :
    Function.Bijective ((projMap π L M).app W) := by
  have h₁ := tensor_frame_bijective (M := (Scheme.Modules.pushforward π).obj M) hs hW
  have h₂ := tensor_frame_bijective (M := M) (isFrameOn_localPullback π hL hs)
    (π.preimage_mono hW)
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  have h₃ : (projMap π L M).app W ∘ (fun t ↦ tensorSections (rs L hW s) t) =
      fun t : Γ(M, π ⁻¹ᵁ W) ↦ tensorSections (rs _ (π.preimage_mono hW) (localPullback π L U s))
        t := by
    funext t
    refine (projMap_app π L M (rs L hW s) t).trans ?_
    rw [rs_localPullback]
  rw [h₃]
  exact h₂

/-- **Projection formula for line bundles.** Let `π : Z ⟶ X` be a morphism of schemes, `L` a line
bundle on `X` and `M` a sheaf of modules on `Z`. The map `L ⊗ π_* M ⟶ π_* (π^* L ⊗ M)` (`projMap`)
that corresponds by adjunction to the composite of the isomorphism
`π^* (L ⊗ π_* M) ≅ π^* L ⊗ π^* π_* M` with the map to `π^* L ⊗ M` given by the counit
`π^* π_* M ⟶ M` is an isomorphism. -/
theorem isIso_projMap (hL : IsLineBundle L) : IsIso (projMap π L M) := by
  have hm : Mono (projMap π L M) := by
    refine Preadditive.mono_of_cancel_zero _ fun ψ hψ ↦ hom_eq_zero_of_affine _ fun W _ p ↦ ?_
    refine eq_of_local fun x hx ↦ ?_
    obtain ⟨U, s, hxU, hs⟩ := exists_frame hL x
    refine ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, (projMap_bijective π M hL hs inf_le_right).1 ?_⟩
    rw [app_rs, rs_zero, map_zero]
    exact (congrArg (rs _ inf_le_left) (congrArg (fun θ ↦ Scheme.Modules.Hom.app θ W p) hψ)).trans
      (rs_zero _ _)
  have he : Epi (projMap π L M) := by
    refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun W y x hx ↦ ?_
    obtain ⟨U, s, hxU, hs⟩ := exists_frame hL x
    obtain ⟨t, ht⟩ := (projMap_bijective π M hL hs (inf_le_right : W ⊓ U ≤ U)).2
      (rs _ inf_le_left y)
    exact ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, t, ht⟩
  exact isIso_of_mono_of_epi _

-- The mixed difference on a closed subscheme is the mixed difference of the direct image.
theorem mix_pushforward {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) [IsClosedImmersion π]
    (d : ℕ) (L : Fin d → X.Modules) (hL : ∀ j, IsLineBundle (L j)) (hM : IsQC M) :
    mix (π ≫ f) d (fun j ↦ (Scheme.Modules.pullback π).obj (L j)) M =
      mix f d L ((Scheme.Modules.pushforward π).obj M) := by
  induction d generalizing M with
  | zero => exact (chi_pushforward f π hM).symm
  | succ d ih =>
    have hL' (i) : IsLineBundle (Fin.init L i) := hL _
    have := isIso_projMap π M (hL (Fin.last d))
    rw [mix_succ, mix_succ, ← ih M (Fin.init L) hL' hM, mix_congr f d _
      (asIso (projMap π (L (Fin.last d)) M)), ← ih _ (Fin.init L) hL'
        (hM.twist ((hL _).pullback π))]
    rfl

end Projection

end MathlibExt.AlgebraicGeometry.ModulesCohomology

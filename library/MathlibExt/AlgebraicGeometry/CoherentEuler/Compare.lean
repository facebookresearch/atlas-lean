/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Twist

/-!
# Comparison of a coherent sheaf with its twist

* `eq_twist`: on a locally Noetherian scheme on which intersections of affine open subsets are
  affine, let `L` be a line bundle with a frame on an affine open subset `V`, `F` a coherent sheaf
  supported in a closed subset `T`, and `φ` a function of sheaves of modules that is additive in
  short exact sequences of coherent sheaves and zero on those supported in `T \ V`. Then `φ` has the
  same value on `F` and on `L ⊗ F`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian CategoryTheory.MonoidalCategory

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SectionExt
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn tensorSections)

universe u

variable {X : Scheme.{u}}

/-! ### Morphisms which are bijective off a closed subset -/

section Bij

variable {E F G : X.Modules} {T : Set X}

private theorem suppIn_kernel_of_bijective (p : E ⟶ F)
    (h : ∀ U : X.Opens, Disjoint (U : Set X) T → Function.Bijective (p.app U)) :
    SuppIn (kernel p) T := fun U hU ↦ by
  refine subsingleton_of_forall_eq 0 fun s ↦ injective_app_of_mono (kernel.ι p) U ((h U hU).1 ?_)
  rw [app_kernel_ι, map_zero, map_zero]

private theorem suppIn_cokernel_of_bijective (p : E ⟶ F)
    (h : ∀ U : X.Opens, Disjoint (U : Set X) T → Function.Bijective (p.app U)) :
    SuppIn (cokernel p) T := fun U hU ↦ by
  refine subsingleton_of_forall_eq 0 fun c ↦ eq_of_local fun x hx ↦ ?_
  obtain ⟨W, i, hxW, q, hq⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective
    (cokernel.π p)).1 inferInstance U c x hx
  obtain ⟨r, rfl⟩ := (h W (hU.mono_left i)).2 q
  refine ⟨W, i, hxW, ?_⟩
  rw [rs_zero]
  exact hq.symm.trans (app_cokernel_π p W r)

variable {A : Type*} [AddCommGroup A] (φ : X.Modules → A)
  (add : ∀ S : ShortComplex X.Modules, S.ShortExact → IsCoh S.X₁ → IsCoh S.X₂ → IsCoh S.X₃ →
    φ S.X₂ = φ S.X₁ + φ S.X₃)
  (small : ∀ F : X.Modules, IsCoh F → SuppIn F T → φ F = 0)
include add small

-- An additive function which vanishes on sheaves supported in `T` takes the same value on two
-- sheaves related by a morphism which is bijective off `T`.
private theorem eq_of_bijective [IsLocallyNoetherian X] (hE : IsCoh E) (hF : IsCoh F) (p : E ⟶ F)
    (h : ∀ U : X.Opens, Disjoint (U : Set X) T → Function.Bijective (p.app U)) : φ E = φ F := by
  have h₁ := add _ (Abelian.kernelImageSES_shortExact p) (hE.kernel p hF.isQC) hE
    (hE.image p hF.isQC)
  have h₂ := add _ (ShortComplex.kernelSequence_shortExact (cokernel.π p)) (hE.image p hF.isQC) hF
    (IsCoh.cokernel p hE.isQC hF)
  have h₃ := small _ (hE.kernel p hF.isQC) (suppIn_kernel_of_bijective p h)
  have h₄ := small _ (IsCoh.cokernel p hE.isQC hF) (suppIn_cokernel_of_bijective p h)
  have h₁' : φ E = φ (kernel p) + φ (Abelian.image p) := h₁
  have h₂' : φ F = φ (Abelian.image p) + φ (cokernel p) := h₂
  rw [h₁', h₂', h₃, h₄, zero_add, add_zero]

-- Comparison of two sheaves through a third one.
private theorem eq_of_roof [IsLocallyNoetherian X] (hF : IsCoh F) (hG : IsCoh G) {Q : X.Modules}
    (hQ : IsQC Q) (α : F ⟶ Q) (β : G ⟶ Q)
    (hα : ∀ U : X.Opens, Disjoint (U : Set X) T → Function.Bijective (α.app U))
    (hβ : ∀ U : X.Opens, Disjoint (U : Set X) T → Function.Bijective (β.app U)) :
    φ F = φ G := by
  let γ : F ⊞ G ⟶ Q := biprod.desc α (-β)
  let S : ShortComplex X.Modules := ShortComplex.mk (biprod.inl : F ⟶ F ⊞ G) biprod.snd (by simp)
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct F G).shortExact
  have hFG : IsCoh (F ⊞ G) := IsCoh.of_X₁_X₃ hS hF hG
  have hE : IsCoh (kernel γ) := hFG.kernel γ hQ
  let p : kernel γ ⟶ F := kernel.ι γ ≫ biprod.fst
  let q : kernel γ ⟶ G := kernel.ι γ ≫ biprod.snd
  have hγ (U : X.Opens) (x : Γ(F ⊞ G, U)) : γ.app U x =
      α.app U ((biprod.fst : F ⊞ G ⟶ F).app U x) - β.app U ((biprod.snd : F ⊞ G ⟶ G).app U x) := by
    have h : γ = biprod.fst ≫ α - biprod.snd ≫ β := by
      change biprod.desc α (-β) = _
      rw [biprod.desc_eq, Preadditive.comp_neg, sub_eq_add_neg]
    rw [h]
    rfl
  have mk {U : X.Opens} (a : Γ(F, U)) (b : Γ(G, U)) (hab : α.app U a = β.app U b) :
      ∃ e : Γ(kernel γ, U), p.app U e = a ∧ q.app U e = b := by
    let x := (biprod.inl : F ⟶ F ⊞ G).app U a + (biprod.inr : G ⟶ F ⊞ G).app U b
    have h₁ : (biprod.fst : F ⊞ G ⟶ F).app U x = a := by
      have e₁ : (biprod.fst : F ⊞ G ⟶ F).app U ((biprod.inl : F ⟶ F ⊞ G).app U a) = a :=
        congrArg (fun θ ↦ Scheme.Modules.Hom.app θ U a) (biprod.inl_fst (X := F) (Y := G))
      have e₂ : (biprod.fst : F ⊞ G ⟶ F).app U ((biprod.inr : G ⟶ F ⊞ G).app U b) = 0 :=
        congrArg (fun θ ↦ Scheme.Modules.Hom.app θ U b) (biprod.inr_fst (X := F) (Y := G))
      exact (map_add _ _ _).trans (by rw [e₁, e₂, add_zero])
    have h₂ : (biprod.snd : F ⊞ G ⟶ G).app U x = b := by
      have e₁ : (biprod.snd : F ⊞ G ⟶ G).app U ((biprod.inl : F ⟶ F ⊞ G).app U a) = 0 :=
        congrArg (fun θ ↦ Scheme.Modules.Hom.app θ U a) (biprod.inl_snd (X := F) (Y := G))
      have e₂ : (biprod.snd : F ⊞ G ⟶ G).app U ((biprod.inr : G ⟶ F ⊞ G).app U b) = b :=
        congrArg (fun θ ↦ Scheme.Modules.Hom.app θ U b) (biprod.inr_snd (X := F) (Y := G))
      exact (map_add _ _ _).trans (by rw [e₁, e₂, zero_add])
    obtain ⟨e, he⟩ := exists_kernel_ι_eq γ U x (by rw [hγ, h₁, h₂, hab, sub_self])
    exact ⟨e, (congrArg _ he).trans h₁, (congrArg _ he).trans h₂⟩
  have inj {U : X.Opens} (e : Γ(kernel γ, U)) (h₁ : p.app U e = 0) (h₂ : q.app U e = 0) :
      e = 0 := by
    refine injective_app_of_mono (kernel.ι γ) U ?_
    rw [map_zero]
    have h := congrArg (fun θ ↦ Scheme.Modules.Hom.app θ U ((kernel.ι γ).app U e))
      (biprod.total (X := F) (Y := G))
    have h' : (biprod.inl : F ⟶ F ⊞ G).app U (p.app U e) +
      (biprod.inr : G ⟶ F ⊞ G).app U (q.app U e) = (kernel.ι γ).app U e := h
    rw [← h', h₁, h₂, map_zero, map_zero, add_zero]
  have rel {U : X.Opens} (e : Γ(kernel γ, U)) : α.app U (p.app U e) = β.app U (q.app U e) := by
    have h := app_kernel_ι γ U e
    rw [hγ, sub_eq_zero] at h
    exact h
  have hp : φ (kernel γ) = φ F := by
    refine eq_of_bijective φ add small hE hF p fun U hU ↦ ⟨?_, fun a ↦ ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun e he ↦ inj e he ((hβ U hU).1 ?_)
      rw [← rel, he, map_zero, map_zero]
    · obtain ⟨b, hb⟩ := (hβ U hU).2 (α.app U a)
      obtain ⟨e, he, -⟩ := mk a b hb.symm
      exact ⟨e, he⟩
  have hq : φ (kernel γ) = φ G := by
    refine eq_of_bijective φ add small hE hG q fun U hU ↦ ⟨?_, fun b ↦ ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun e he ↦ inj e ((hα U hU).1 ?_) he
      rw [rel, he, map_zero, map_zero]
    · obtain ⟨a, ha⟩ := (hα U hU).2 (β.app U b)
      obtain ⟨e, -, he⟩ := mk a b ha
      exact ⟨e, he⟩
  rw [← hp, hq]

end Bij

/-! ### Comparison of a sheaf with its twist -/

section Compare

variable {L : X.Modules} {V : X.Opens} (s : Γ(L, V)) (F : X.Modules)

-- Multiplication by a section of `L` over `V`, on sections.
private def twFun (U : X.Opens) (t : Γ(F, U)) : Γ(loc V (L ⊗ F), U) :=
  locMk V (L ⊗ F) U
    (tensorSections (rs L (inf_le_left : V ⊓ U ≤ V) s) (rs F (inf_le_right : V ⊓ U ≤ U) t))

private theorem locSec_twFun (U : X.Opens) (t : Γ(F, U)) : locSec V (L ⊗ F) U (twFun s F U t) =
    tensorSections (rs L (inf_le_left : V ⊓ U ≤ V) s) (rs F (inf_le_right : V ⊓ U ≤ U) t) :=
  locSec_locMk V (L ⊗ F) U _

private theorem twFun_add (U : X.Opens) (t t' : Γ(F, U)) :
    twFun s F U (t + t') = twFun s F U t + twFun s F U t' := by
  refine locSec_injective V (L ⊗ F) U ?_
  have h (a b : Γ(loc V (L ⊗ F), U)) :
      locSec V (L ⊗ F) U (a + b) = locSec V (L ⊗ F) U a + locSec V (L ⊗ F) U b :=
    rs_add (L ⊗ F) (im_pre V U).ge _ _
  rw [h, locSec_twFun, rs_add, Scheme.Modules.tensorSections_add_right, ← locSec_twFun,
    ← locSec_twFun]

private theorem twFun_smul (U : X.Opens) (a : Γ(X, U)) (t : Γ(F, U)) :
    twFun s F U (a • t) = a • twFun s F U t := by
  refine locSec_injective V (L ⊗ F) U ?_
  rw [locSec_twFun, rs_smul, Scheme.Modules.tensorSections_smul_right, locSec_smul, locSec_twFun]

private theorem twFun_rs {U W : X.Opens} (h : W ≤ U) (t : Γ(F, U)) :
    twFun s F W (rs F h t) = rs (loc V (L ⊗ F)) h (twFun s F U t) := by
  refine locSec_injective V (L ⊗ F) W ?_
  rw [locSec_twFun, locSec_rs, locSec_twFun, rs_tensorSections, rs_rs, rs_rs, rs_rs]

-- Multiplication by a section of `L` over `V`, as a morphism to the extension of the twist.
private def twMap : F ⟶ loc V (L ⊗ F) :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (twFun s F U.unop) (twFun_add s F U.unop))
      naturality U W i := by
        ext t
        exact twFun_rs s F (leOfHom i.unop) t }
    fun U a t ↦ twFun_smul s F U.unop a t⟩

private theorem locSec_twMap (U : X.Opens) (t : Γ(F, U)) :
    locSec V (L ⊗ F) U ((twMap s F).app U t) =
    tensorSections (rs L (inf_le_left : V ⊓ U ≤ V) s) (rs F (inf_le_right : V ⊓ U ≤ U) t) :=
  locSec_twFun s F U t

variable {F}

private theorem twMap_bijective {s : Γ(L, V)} (hs : IsFrameOn s V) {T : Set X} (hT : IsClosed T)
    (hF : SuppIn F T) {W : X.Opens} (hW : Disjoint (W : Set X) (T \ V)) :
    Function.Bijective ((twMap s F).app W) := by
  have h₁ := rs_bijective hT hF hW
  have h₂ := tensor_frame_bijective (M := F) hs (inf_le_left : V ⊓ W ≤ V)
  have h₃ : Function.Bijective (locSec V (L ⊗ F) W ∘ (twMap s F).app W) := by
    have : locSec V (L ⊗ F) W ∘ (twMap s F).app W =
        (fun t ↦ tensorSections (rs L (inf_le_left : V ⊓ W ≤ V) s) t) ∘
          rs F (inf_le_right : V ⊓ W ≤ W) := funext fun t ↦ locSec_twMap s F W t
    rw [this]
    exact h₂.comp h₁
  have h₄ : Function.Bijective (locSec V (L ⊗ F) W) :=
    ⟨locSec_injective V _ W, fun t ↦ ⟨locMk V _ W t, locSec_locMk V _ W t⟩⟩
  exact (Function.Bijective.of_comp_iff' h₄ _).1 h₃

-- An additive function which vanishes on sheaves supported in `T \ V` takes the same value on a
-- sheaf supported in `T` and on its twist, when the line bundle is trivial on `V`.
theorem eq_twist [IsLocallyNoetherian X] (hX : AffInf X) (hL : IsLineBundle L)
    (hV : IsAffineOpen V) {s : Γ(L, V)} (hs : IsFrameOn s V) {T : Set X} (hT : IsClosed T)
    (hF : IsCoh F) (hFT : SuppIn F T) {A : Type*} [AddCommGroup A] (φ : X.Modules → A)
    (add : ∀ S : ShortComplex X.Modules, S.ShortExact → IsCoh S.X₁ → IsCoh S.X₂ → IsCoh S.X₃ →
      φ S.X₂ = φ S.X₁ + φ S.X₃)
    (small : ∀ F : X.Modules, IsCoh F → SuppIn F (T \ V) → φ F = 0) : φ F = φ (L ⊗ F) :=
  eq_of_roof φ add small hF (hF.twist hL) ((hF.isQC.twist hL).loc hX hV) (twMap s F)
    (locUnit V (L ⊗ F)) (fun _ hU ↦ twMap_bijective hs hT hFT hU)
    fun _ hU ↦ locUnit_bijective hT (hFT.twist hL) hU

end Compare

end MathlibExt.AlgebraicGeometry.ModulesCohomology

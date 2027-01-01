/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies
public import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank

/-!
# Local frames for twisted bundles

Tensoring with a line frame identifies sections of any module with those of its
twist. This gives both the untwisting map and the prescribed bases of all powers.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Module TopologicalSpace
open CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.NativeTensorComparisons
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (moduleTensor)
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies

universe u

variable {X : Scheme.{u}} {M L : X.Modules} {U V : X.Opens}

/-- The sheafification unit from the tensor of the two section modules over an open
to sections of their sheaf tensor product on that open. -/
@[expose] public def localTensorLift (M L : X.Modules) (U : X.Opens) :
    Γ(M, U) ⊗[Γ(X, U)] Γ(L, U) →ₗ[Γ(X, U)] Γ(moduleTensor X M L, U) :=
  (((moduleAdjunction X).unit.app (M.val ⊗ L.val)).app (op U)).hom

/-- Tensoring a section of `M` with a fixed section of `L` on the same open, as a linear
map to sections of the sheafified tensor product. -/
@[expose] public def tensorWith (M : X.Modules) (t : Γ(L, U)) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(moduleTensor X M L, U) :=
  (localTensorLift M L U).comp ((TensorProduct.mk Γ(X, U) Γ(M, U) Γ(L, U)).flip t)

/-- Restricting a local pure tensor amounts to restricting both factors, by
`Scheme.Modules.map_tensorSections` through `Scheme.Modules.moduleTensorIso`. -/
public lemma map_localTensor (i : V ⟶ U) (e : Γ(M, U)) (t : Γ(L, U)) :
    (moduleTensor X M L).presheaf.map i.op (localTensor M L U e t) =
      localTensor M L V (M.presheaf.map i.op e) (L.presheaf.map i.op t) := by
  let φ := (Scheme.Modules.moduleTensorIso M L).hom
  apply (ConcreteCategory.bijective_of_isIso (φ.app V)).1
  exact (PresheafOfModules.naturality_apply φ.val i.op (localTensor M L U e t)).trans
    (Scheme.Modules.map_tensorSections i e t)

/-- A scalar on the second factor moves to the first by
`Scheme.Modules.tensorSections_smul_right` and `Scheme.Modules.tensorSections_smul_left`
through `Scheme.Modules.moduleTensorIso`. -/
public lemma localTensor_smul_right (e : Γ(M, U)) (c : Γ(X, U)) (t : Γ(L, U)) :
    localTensor M L U e (c • t) = localTensor M L U (c • e) t := by
  apply (ConcreteCategory.bijective_of_isIso ((Scheme.Modules.moduleTensorIso M L).hom.app U)).1
  exact (Scheme.Modules.tensorSections_smul_right c e t).trans
    (Scheme.Modules.tensorSections_smul_left c e t).symm

private lemma bijective_tmul {A B R : Type u} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (t : B) (h : Function.Bijective fun c : R => c • t) :
    Function.Bijective fun a : A => a ⊗ₜ[R] t := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R B t) h
  let f := (TensorProduct.rid R A).symm.trans (TensorProduct.congr (LinearEquiv.refl R A) e)
  have he : e 1 = t := one_smul R t
  convert f.bijective using 1
  funext a
  rw [LinearEquiv.trans_apply, TensorProduct.rid_symm_apply, TensorProduct.congr_tmul, he]
  rfl

variable {t : Γ(L, U)}

private lemma tensorWith_injective (M : X.Modules) (ht : Scheme.Modules.IsFrameOn t U) :
    Function.Injective (tensorWith M t) := by
  let J := Opens.grothendieckTopology X
  let η := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map
    ((moduleAdjunction X).unit.app (M.val ⊗ L.val))
  have : Presheaf.IsLocallyInjective J η :=
    ((J.W_iff_isLocallyBijective η).mp (unit_localIso X _)).1
  intro a b hab
  apply M.isSheaf.section_ext
  intro x hx
  obtain ⟨W, i, hw, hxw⟩ := Presheaf.equalizerSieve_mem J η (X := op U)
    (a ⊗ₜ[Γ(X, U)] t) (b ⊗ₜ[Γ(X, U)] t) hab x hx
  refine ⟨W, i.le, hxw, ?_⟩
  exact (bijective_tmul (A := Γ(M, W)) _ (ht i.le i.le)).1 hw

/-- If a section of `L` is a frame on its domain, tensoring with it is bijective on
sections of any module there. The sheafification unit is locally bijective by
`NativeTensorComparisons.unit_localIso`. -/
public lemma tensorWith_bijective (M : X.Modules) (ht : Scheme.Modules.IsFrameOn t U) :
    Function.Bijective (tensorWith M t) := by
  refine ⟨tensorWith_injective M ht, fun y => ?_⟩
  let J := Opens.grothendieckTopology X
  let η := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map
    ((moduleAdjunction X).unit.app (M.val ⊗ L.val))
  have : Presheaf.IsLocallySurjective J η :=
    ((J.W_iff_isLocallyBijective η).mp (unit_localIso X _)).2
  have local_lift (x : U) : ∃ (V : X.Opens) (i : V ⟶ U), x.val ∈ V ∧ ∃ a : Γ(M, V),
      localTensor M L V a (L.presheaf.map i.op t) = (moduleTensor X M L).presheaf.map i.op y := by
    obtain ⟨V, i, ⟨z, hz⟩, hv⟩ := Presheaf.imageSieve_mem J η (U := op U) y x x.property
    obtain ⟨a, ha⟩ := (bijective_tmul (A := Γ(M, V)) _ (ht i.le i.le)).2 z
    exact ⟨V, i, hv, a, (congrArg (localTensorLift M L V) ha).trans hz⟩
  choose V i hv a ha using local_lift
  have cover : U ≤ ⨆ x, V x := fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hv ⟨x, hx⟩⟩
  have res (x : U) {W : X.Opens} (j : W ⟶ V x) :
      localTensor M L W (M.presheaf.map j.op (a x)) (L.presheaf.map (j ≫ i x).op t) =
        (moduleTensor X M L).presheaf.map (j ≫ i x).op y := by
    rw [op_comp, Functor.map_comp, Functor.map_comp, comp_apply, comp_apply, ← map_localTensor, ha]
  let S : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩
  obtain ⟨s, hs, -⟩ := S.existsUnique_gluing' V U i cover a (by
    intro x z
    let j : V x ⊓ V z ⟶ V x := homOfLE inf_le_left
    let k : V x ⊓ V z ⟶ V z := homOfLE inf_le_right
    apply tensorWith_injective M ((ht.map (j ≫ i x)).mono (j ≫ i x).le)
    have h : j ≫ i x = k ≫ i z := Subsingleton.elim _ _
    exact (res x j).trans (by rw [h]; exact (res z k).symm))
  refine ⟨s, ?_⟩
  let T : TopCat.Sheaf Ab X.carrier :=
    ⟨(moduleTensor X M L).presheaf, (moduleTensor X M L).isSheaf⟩
  apply T.eq_of_locally_eq' V U i cover
  intro x
  change (moduleTensor X M L).presheaf.map (i x).op (localTensor M L U s t) = _
  rw [map_localTensor, show M.presheaf.map (i x).op s = a x from hs x]
  exact ha x

/-- Over any open, the fixed local tensor power in degree `n` scales by the `n`th
power of the scalar. -/
public lemma localPower_smul (t : Γ(L, U)) (c : Γ(X, U)) (n : ℕ) :
    localPower L U (c • t) n = c ^ n • localPower L U t n := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [localPower, localPower, ih, localTensor_smul_right, smul_smul, ← pow_succ']
    exact (tensorWith (power L n) t).map_smul _ _

/-- The local tensor power of any section restricts to the same power of its restriction. -/
public lemma map_localPower (i : V ⟶ U) (t : Γ(L, U)) (n : ℕ) :
    (power L n).presheaf.map i.op (localPower L U t n) =
      localPower L V (L.presheaf.map i.op t) n := by
  induction n with
  | zero => exact (X.presheaf.map i.op).hom.map_one
  | succ n ih =>
    change (moduleTensor X (power L n) L).presheaf.map i.op
      (localTensor _ _ _ (localPower L U t n) t) = _
    rw [map_localTensor, ih, localPower]

private lemma power_basis (ht : Scheme.Modules.IsFrameOn t U) (n : ℕ) :
    ∃ b : Basis Unit Γ(X, U) Γ(power L n, U), b () = localPower L U t n := by
  induction n with
  | zero => exact ⟨Basis.singleton Unit Γ(X, U), Basis.singleton_apply Unit Γ(X, U) ()⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    let e := LinearEquiv.ofBijective (tensorWith (power L n) t) (tensorWith_bijective _ ht)
    refine ⟨b.map e, ?_⟩
    erw [Basis.map_apply, hb]
    rfl

/-- Around each point of a scheme, a twisted bundle of any finite rank has an affine
twisted frame whose line generator is a frame on every smaller open. The bundle basis
comes from `CurveVectorBundles.IsVectorBundle.exists_basis`. -/
public lemma TwistedBundle.exists_affine_frame {r : ℕ} (E : TwistedBundle X L r) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ F : AffineTwistedFrame E U,
      Scheme.Modules.IsFrameOn (F.lineBasis ()) U := by
  obtain ⟨V, hx, _, hv⟩ := E.bundle.exists_basis x
  obtain ⟨W, hxw, ⟨e⟩⟩ := E.twistLine x
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit W e
  obtain ⟨_, ⟨U, hu, rfl⟩, hxu, h : U ≤ V ⊓ W⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ V ⊓ W from ⟨hx, hxw⟩) (V ⊓ W).2
  obtain ⟨b, -⟩ := hv U (h.trans inf_le_left)
  let j := homOfLE (h.trans inf_le_right)
  let t := L.presheaf.map j.op s
  let eL := LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, U) Γ(L, U) t) (hs j.le j.le)
  let l := (Basis.singleton Unit Γ(X, U)).map eL
  have hl : Scheme.Modules.IsFrameOn (l ()) U := by
    have hlt : l () = t := by
      unfold l
      rw [Basis.map_apply, Basis.singleton_apply]
      exact one_smul Γ(X, U) t
    rw [hlt]
    exact (hs.map j).mono j.le
  let q := LinearEquiv.ofBijective (tensorWith E.module (l ())) (tensorWith_bijective _ hl)
  choose p hp using power_basis hl
  exact ⟨U, hxu, ⟨hu, b, l, q.symm, q.symm_apply_apply, p, hp⟩, hl⟩

end MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies

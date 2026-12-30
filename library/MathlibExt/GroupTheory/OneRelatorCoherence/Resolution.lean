/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.RepresentationTheory.GroupAlgebraAugmentationIdeal

/-!
# Second syzygies over group algebras
-/

@[expose] public section

universe u v w

open TensorProduct CategoryTheory Representation MonoidAlgebra

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

variable {K : Type u} {G : Type v} [Field K] [Group G]

section Rep

variable (K G)
variable (N : Type (max u v)) [AddCommGroup N] [Module (MonoidAlgebra K G) N] [Module K N]
  [IsScalarTower K (MonoidAlgebra K G) N]

-- Representation associated to a module over the group algebra.
noncomputable abbrev rep : Representation K G N := Representation.ofModule' N

-- A group element acts by its image in the group algebra.
theorem rep_apply (g : G) (x : N) : rep K G N g x = MonoidAlgebra.of K G g • x := by
  simp [rep, Representation.ofModule']

-- Identify the original module with the module of its associated representation.
noncomputable def eqv : N ≃ₗ[MonoidAlgebra K G] (rep K G N).asModule where
  toAddEquiv := (Representation.asModuleEquiv _).symm.toAddEquiv
  map_smul' r x := by
    change (rep K G N).asModuleEquiv.symm (r • x) = r • (rep K G N).asModuleEquiv.symm x
    rw [LinearEquiv.symm_apply_eq, Representation.asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply]
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_smul, ha, hb, map_add, LinearMap.add_apply]
    | single g c =>
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, rep_apply]
      rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.of K G g by
        simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]]
      rw [smul_assoc]

end Rep

section AsModule

variable {V W : Type (max u v)} [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
  {ρ : Representation K G V} {σ : Representation K G W}

-- View an intertwining map as a linear map over the group algebra.
noncomputable def toLin (f : IntertwiningMap ρ σ) : ρ.asModule →ₗ[MonoidAlgebra K G] σ.asModule :=
  IntertwiningMap.equivLinearMapAsModule ρ σ f

private theorem toLin_apply (f : IntertwiningMap ρ σ) (x : ρ.asModule) :
    σ.asModuleEquiv (toLin f x) = f (ρ.asModuleEquiv x) := rfl

private noncomputable def toLinEquiv
    (e : ρ.Equiv σ) : ρ.asModule ≃ₗ[MonoidAlgebra K G] σ.asModule :=
  LinearEquiv.ofLinearMap (toLin e.toIntertwiningMap) (toLin e.symm.toIntertwiningMap)
    (by ext x; exact e.apply_symm_apply x) (by ext x; exact e.symm_apply_apply x)

end AsModule

section Shear

variable {W : Type (max u v)} [AddCommGroup W] [Module K W] (σ : Representation K G W)

private noncomputable def shearAux (s : Bool) :
    MonoidAlgebra K G →ₗ[K] W →ₗ[K] (MonoidAlgebra K G ⊗[K] W) :=
  Finsupp.linearCombination K (fun g : G =>
      (TensorProduct.mk K (MonoidAlgebra K G) W (single g 1)) ∘ₗ σ (if s then g⁻¹ else g)) ∘ₗ
    (coeffLinearEquiv K).toLinearMap

private theorem shearAux_single (s : Bool) (g : G) (c : K) (w : W) :
    shearAux σ s (single g c) w = single g c ⊗ₜ σ (if s then g⁻¹ else g) w := by
  simp [shearAux, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
    TensorProduct.smul_tmul', MonoidAlgebra.smul_single]

private noncomputable def shearMap
    (s : Bool) : MonoidAlgebra K G ⊗[K] W →ₗ[K] MonoidAlgebra K G ⊗[K] W :=
  TensorProduct.lift (shearAux σ s)

private theorem shearMap_tmul (s : Bool) (g : G) (c : K) (w : W) :
    shearMap σ s (single g c ⊗ₜ w) = single g c ⊗ₜ σ (if s then g⁻¹ else g) w := by
  simp [shearMap, shearAux_single]

private theorem shearMap_comp (s : Bool) : shearMap σ s ∘ₗ shearMap σ (!s) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x w
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb ⊢
    rw [add_tmul, map_add, map_add, ha, hb]
  | single g c =>
    simp only [LinearMap.comp_apply, LinearMap.id_apply, shearMap_tmul]
    cases s <;> simp [← mul_apply_eq_comp, ← map_mul]

private noncomputable def shear : ((leftRegular K G).tprod σ).Equiv
    ((leftRegular K G).tprod (Representation.trivial K G W)) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (shearMap σ true) (shearMap σ false) (shearMap_comp σ true)
      (shearMap_comp σ false))
    (fun g => by
      apply TensorProduct.ext'
      intro x w
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [LinearMap.comp_apply] at ha hb ⊢
        simp only [add_tmul, map_add, ha, hb]
      | single h c =>
        change shearMap σ true (((leftRegular K G).tprod σ) g (single h c ⊗ₜ w)) =
          ((leftRegular K G).tprod (Representation.trivial K G W)) g
            (shearMap σ true (single h c ⊗ₜ w))
        rw [Representation.tprod_apply, Representation.tprod_apply, TensorProduct.map_tmul,
          shearMap_tmul, TensorProduct.map_tmul, ofMulAction_single, shearMap_tmul]
        simp only [ite_true, smul_eq_mul]
        congr 1
        rw [mul_inv_rev, ← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
        simp)

end Shear

section Equivs

variable {V V' W W' : Type (max u v)} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

private noncomputable def equivRTensor {ρ : Representation K G V} {ρ' : Representation K G V'}
    (e : ρ.Equiv ρ') (σ : Representation K G W) : (ρ.tprod σ).Equiv (ρ'.tprod σ) :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl K W))
    (fun g => by
      apply TensorProduct.ext'
      intro x w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
        Representation.tprod_apply, TensorProduct.map_tmul, LinearEquiv.refl_apply]
      congr 1
      exact congrFun (congrArg DFunLike.coe (e.toIntertwiningMap.isIntertwining' g)) x)

private noncomputable def equivFinsupp {ρ : Representation K G V} {ρ' : Representation K G V'}
    (e : ρ.Equiv ρ') (α : Type (max u v)) : (ρ.finsupp α).Equiv (ρ'.finsupp α) :=
  Representation.Equiv.mk (Finsupp.mapRange.linearEquiv e.toLinearEquiv)
    (fun g => by
      ext i x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply,
        finsupp_single, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
      rw [show e.toLinearEquiv (ρ g x) = ρ' g (e.toLinearEquiv x) from
        IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x])

private noncomputable def equivTrivial (f : W ≃ₗ[K] W') :
    (Representation.trivial K G W).Equiv (Representation.trivial K G W') :=
  Representation.Equiv.mk f (fun g => by ext; simp)

end Equivs

section Free

variable (α β : Type (max u v))

private noncomputable def freeFinsuppEquiv :
    (free K G (α × β)).Equiv ((free K G β).finsupp α) :=
  Representation.Equiv.mk (Finsupp.curryLinearEquiv K)
    (fun g => by
      ext ⟨a, b⟩ x
      simp [Finsupp.curryLinearEquiv, Finsupp.curry_single])

end Free

section More

variable {V W W' : Type (max u v)} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup W'] [Module K W']

private noncomputable def equivLTensor (ρ : Representation K G V) {σ : Representation K G W}
    {σ' : Representation K G W'} (e : σ.Equiv σ') : (ρ.tprod σ).Equiv (ρ.tprod σ') :=
  Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl K V) e.toLinearEquiv)
    (fun g => by
      apply TensorProduct.ext'
      intro x w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
        Representation.tprod_apply, TensorProduct.map_tmul, LinearEquiv.refl_apply]
      rw [show e.toLinearEquiv (σ g w) = σ' g (e.toLinearEquiv w) from
        IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g w])

private theorem leftRegular_apply (g : G) (x : MonoidAlgebra K G) :
    leftRegular K G g x = MonoidAlgebra.of K G g * x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, mul_add]
  | single h c => simp [MonoidAlgebra.single_mul_single]

end More

section RepOf

variable (K G)
variable (N : Type (max u v)) [AddCommGroup N] [Module (MonoidAlgebra K G) N] [Module K N]
  [IsScalarTower K (MonoidAlgebra K G) N]

-- View a module homomorphism as an intertwiner for the associated representations.
noncomputable def intw {N' : Type (max u v)} [AddCommGroup N'] [Module (MonoidAlgebra K G) N']
    [Module K N'] [IsScalarTower K (MonoidAlgebra K G) N'] (φ : N →ₗ[MonoidAlgebra K G] N') :
    (rep K G N).IntertwiningMap (rep K G N') :=
  LinearMap.intertwiningMap_of_isIntertwiningMap (rep K G N) (rep K G N') (φ.restrictScalars K)
    (fun g x => by rw [rep_apply, rep_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, map_smul])

private noncomputable def repFreeEquiv (ι : Type (max u v)) :
    (rep K G (ι →₀ MonoidAlgebra K G)).Equiv (free K G ι) :=
  Representation.Equiv.mk (LinearEquiv.refl K _)
    (fun g => by
      ext i x
      simp [rep_apply, leftRegular_apply, Finsupp.smul_single])

end RepOf

section Proj

variable {W : Type (max u v)} [AddCommGroup W] [Module K W] (σ : Representation K G W)

private theorem projective_tprod_free (ι : Type (max u v)) :
    Module.Projective (MonoidAlgebra K G)
      ((rep K G (ι →₀ MonoidAlgebra K G)).tprod σ).asModule := by
  let β := Module.Free.ChooseBasisIndex K W
  let f : W ≃ₗ[K] MonoidAlgebra K β :=
    (Module.Free.chooseBasis K W).repr ≪≫ₗ (MonoidAlgebra.coeffLinearEquiv K).symm
  let E : ((rep K G (ι →₀ MonoidAlgebra K G)).tprod σ).Equiv (free K G (ι × β)) :=
    ((((((equivRTensor (repFreeEquiv K G ι) σ).trans
      (finsuppTensorLeft (leftRegular K G) σ ι)).trans
      (equivFinsupp (shear σ) ι)).trans
      (equivFinsupp (equivLTensor (leftRegular K G) (equivTrivial (G := G) f)) ι)).trans
      (equivFinsupp (leftRegularTensorTrivialIsoFree β) ι)).trans
      (freeFinsuppEquiv ι β).symm)
  have hF : Module.Free (MonoidAlgebra K G) (free K G (ι × β)).asModule :=
    free_asModule_free K G (ι × β)
  have hP : Module.Projective (MonoidAlgebra K G) (free K G (ι × β)).asModule :=
    Module.Projective.of_free
  exact Module.Projective.of_equiv (toLinEquiv E).symm

private theorem projective_tprod
    (Q : Type (max u v)) [AddCommGroup Q] [Module (MonoidAlgebra K G) Q]
    [Module K Q] [IsScalarTower K (MonoidAlgebra K G) Q] [Module.Projective (MonoidAlgebra K G) Q] :
    Module.Projective (MonoidAlgebra K G) ((rep K G Q).tprod σ).asModule := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance :
    Module.Projective (MonoidAlgebra K G) Q)
  have := projective_tprod_free σ Q
  let i := toLin ((intw K G Q s).rTensor σ)
  let p := toLin ((intw K G (Q →₀ MonoidAlgebra K G)
    (Finsupp.linearCombination (MonoidAlgebra K G) (id : Q → Q))).rTensor σ)
  refine Module.Projective.of_split i p ?_
  apply LinearMap.ext
  intro x
  change ((rep K G Q).tprod σ).asModuleEquiv.symm
    (((Finsupp.linearCombination (MonoidAlgebra K G) id).restrictScalars K).rTensor W
      ((s.restrictScalars K).rTensor W (((rep K G Q).tprod σ).asModuleEquiv x))) = x
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hs' : ((Finsupp.linearCombination (MonoidAlgebra K G) id).restrictScalars K) ∘ₗ
      (s.restrictScalars K) = LinearMap.id := by
    ext y; exact congrArg (fun F => F y) hs
  rw [hs', LinearMap.rTensor_id, LinearMap.id_apply]
  rfl

end Proj

-- The ideal component of the group algebra augmentation ideal construction.
noncomputable abbrev augIdeal (K : Type u) (G : Type v) [Field K] [Group G] :
    Ideal (MonoidAlgebra K G) :=
  (WantedExt.RepresentationTheory.AugmentationIdeal.augmentationIdeal G K).val.2

-- Test membership by sending every group element to 1.
theorem mem_augIdeal (y : MonoidAlgebra K G) :
    y ∈ augIdeal K G ↔ MonoidAlgebra.lift K K G 1 y = 0 := by
  rw [(WantedExt.RepresentationTheory.AugmentationIdeal.augmentationIdeal G K).property.2.2]
  simp [MonoidAlgebra.lift_apply]

-- A projective resolution 0 → Q₂ → Q₁ → I → 0 of the augmentation ideal I of length one.
def AugResolution (K : Type u) (G : Type v) [Field K] [Group G] : Prop :=
  ∃ (Q₁ Q₂ : Type (max u v)) (_ : AddCommGroup Q₁) (_ : Module (MonoidAlgebra K G) Q₁)
    (_ : Module K Q₁) (_ : IsScalarTower K (MonoidAlgebra K G) Q₁)
    (_ : AddCommGroup Q₂) (_ : Module (MonoidAlgebra K G) Q₂)
    (_ : Module K Q₂) (_ : IsScalarTower K (MonoidAlgebra K G) Q₂)
    (_ : Module.Projective (MonoidAlgebra K G) Q₁) (_ : Module.Projective (MonoidAlgebra K G) Q₂)
    (d : Q₂ →ₗ[MonoidAlgebra K G] Q₁) (p : Q₁ →ₗ[MonoidAlgebra K G] augIdeal K G),
    Function.Injective d ∧ Function.Surjective p ∧ LinearMap.range d = LinearMap.ker p

private noncomputable def augIntw : (rep K G (MonoidAlgebra K G)).IntertwiningMap
    (Representation.trivial K G (ULift.{v} K)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((ULift.moduleEquiv (R := K) (M := K)).symm.toLinearMap ∘ₗ
      (MonoidAlgebra.lift K K G 1 : MonoidAlgebra K G →ₐ[K] K).toLinearMap)
    (fun g x => by simp [rep_apply])

section ShortExact

variable {V₁ V₂ V₃ W : Type (max u v)} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] [AddCommGroup V₃] [Module K V₃] [AddCommGroup W] [Module K W]
  {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂} {ρ₃ : Representation K G V₃}
  (σ : Representation K G W)

private theorem rTensor_comp_zero (F : IntertwiningMap ρ₁ ρ₂) (P : IntertwiningMap ρ₂ ρ₃)
    (hex : Function.Exact F P) (y : V₁ ⊗[K] W) :
    (P.toLinearMap.rTensor W) ((F.toLinearMap.rTensor W) y) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rw [show P.toLinearMap ∘ₗ F.toLinearMap = 0 from
    LinearMap.ext fun y => hex.apply_apply_eq_zero y]
  simp

private noncomputable def tensorSC (F : IntertwiningMap ρ₁ ρ₂) (P : IntertwiningMap ρ₂ ρ₃)
    (hex : Function.Exact F P) : ShortComplex (ModuleCat.{max u v} (MonoidAlgebra K G)) :=
  ShortComplex.mk (ModuleCat.ofHom (toLin (F.rTensor σ)))
    (ModuleCat.ofHom (toLin (P.rTensor σ))) (by
      ext x
      exact rTensor_comp_zero F P hex x)

private theorem shortExact_rTensor (F : IntertwiningMap ρ₁ ρ₂) (P : IntertwiningMap ρ₂ ρ₃)
    (hex : Function.Exact F P) (hinj : Function.Injective F) (hsurj : Function.Surjective P) :
    (tensorSC σ F P hex).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · change Function.Exact (F.toLinearMap.rTensor W) (P.toLinearMap.rTensor W)
    exact rTensor_exact W hex hsurj
  · change Function.Injective (F.toLinearMap.rTensor W)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ hinj
  · change Function.Surjective (P.toLinearMap.rTensor W)
    exact LinearMap.rTensor_surjective W hsurj

private theorem toLin_rTensor_injective (F : IntertwiningMap ρ₁ ρ₂) (hinj : Function.Injective F) :
    Function.Injective (toLin (F.rTensor σ)) := by
  change Function.Injective (F.toLinearMap.rTensor W)
  exact Module.Flat.rTensor_preserves_injective_linearMap _ hinj

private theorem toLin_rTensor_surjective
    (P : IntertwiningMap ρ₂ ρ₃) (hsurj : Function.Surjective P) :
    Function.Surjective (toLin (P.rTensor σ)) := by
  change Function.Surjective (P.toLinearMap.rTensor W)
  exact LinearMap.rTensor_surjective W hsurj

private theorem toLin_rTensor_exact (F : IntertwiningMap ρ₁ ρ₂) (P : IntertwiningMap ρ₂ ρ₃)
    (hex : Function.Exact F P) (hsurj : Function.Surjective P) :
    Function.Exact (toLin (F.rTensor σ)) (toLin (P.rTensor σ)) := by
  change Function.Exact (F.toLinearMap.rTensor W) (P.toLinearMap.rTensor W)
  exact rTensor_exact W hex hsurj

end ShortExact

private theorem projective_ker_of_pd {R : Type w} [Ring R] (m : ℕ) (f : (Fin m → R) →ₗ[R] R)
    (h : HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ LinearMap.range f)) 3) :
    Module.Projective R (LinearMap.ker f) := by
  have hS3 := LinearMap.shortExact_shortComplexKer
    (Submodule.mkQ_surjective (LinearMap.range f))
  have hR : Projective (ModuleCat.of R R) := (IsProjective.iff_projective R).mp inferInstance
  have h2 : HasProjectiveDimensionLT
      (ModuleCat.of R (LinearMap.ker (LinearMap.range f).mkQ)) 2 :=
    (hS3.hasProjectiveDimensionLT_X₃_iff 1 hR).mp h
  let g : (Fin m → R) →ₗ[R] LinearMap.ker (LinearMap.range f).mkQ :=
    f.codRestrict _ (fun x => by simp)
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [Submodule.ker_mkQ] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  have hS4 := LinearMap.shortExact_shortComplexKer hg
  have hF : Projective (ModuleCat.of R (Fin m → R)) :=
    (IsProjective.iff_projective (Fin m → R)).mp inferInstance
  have h1 : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker g)) 1 :=
    (hS4.hasProjectiveDimensionLT_X₃_iff 0 hF).mp h2
  have hP : Module.Projective R (LinearMap.ker g) :=
    (IsProjective.iff_projective _).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr h1)
  have hk : LinearMap.ker g = LinearMap.ker f := LinearMap.ker_codRestrict _ _ _
  exact hk ▸ hP

private noncomputable def trivialTensorEquiv {W : Type (max u v)} [AddCommGroup W] [Module K W]
    (σ : Representation K G W) :
    ((Representation.trivial K G (ULift.{v} K)).tprod σ).Equiv σ :=
  Representation.Equiv.mk
    ((TensorProduct.congr (ULift.moduleEquiv (R := K) (M := K)) (LinearEquiv.refl K W)).trans
      (TensorProduct.lid K W))
    (fun g => by
      apply TensorProduct.ext'
      intro c w
      simp [Representation.tprod_apply])

private noncomputable def isoOfEquiv {V W : Type (max u v)} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {ρ : Representation K G V} {σ : Representation K G W}
    (e : ρ.Equiv σ) :
    ModuleCat.of (MonoidAlgebra K G) ρ.asModule ≅ ModuleCat.of (MonoidAlgebra K G) σ.asModule where
  hom := ModuleCat.ofHom (toLin e.toIntertwiningMap)
  inv := ModuleCat.ofHom (toLin e.symm.toIntertwiningMap)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

variable (K G) in
private noncomputable def isoRep
    (N : Type (max u v)) [AddCommGroup N] [Module (MonoidAlgebra K G) N]
    [Module K N] [IsScalarTower K (MonoidAlgebra K G) N] :
    ModuleCat.of (MonoidAlgebra K G) (rep K G N).asModule ≅ ModuleCat.of (MonoidAlgebra K G) N where
  hom := ModuleCat.ofHom (eqv K G N).symm.toLinearMap
  inv := ModuleCat.ofHom (eqv K G N).toLinearMap
  hom_inv_id := by ext x; exact (eqv K G N).apply_symm_apply x
  inv_hom_id := by ext x; exact (eqv K G N).symm_apply_apply x

private theorem pd_lt_three (h : AugResolution K G) (M : Type (max u v)) [AddCommGroup M]
    [Module (MonoidAlgebra K G) M] [Module K M] [IsScalarTower K (MonoidAlgebra K G) M] :
    HasProjectiveDimensionLT (ModuleCat.of (MonoidAlgebra K G) M) 3 := by
  obtain ⟨Q₁, Q₂, _, _, _, _, _, _, _, _, _, _, d, p, hd, hp, hdp⟩ := h
  set σ := rep K G M
  -- first short exact sequence
  have hex₁ : Function.Exact (intw K G Q₂ d) (intw K G Q₁ p) := by
    change Function.Exact d p
    exact LinearMap.exact_iff.mpr hdp.symm
  have hS₁ := shortExact_rTensor σ (intw K G Q₂ d) (intw K G Q₁ p) hex₁ hd hp
  have hP₁ : Projective (tensorSC σ (intw K G Q₂ d) (intw K G Q₁ p) hex₁).X₂ :=
    (IsProjective.iff_projective _).mp (projective_tprod σ Q₁)
  have hP₂ : HasProjectiveDimensionLT (tensorSC σ (intw K G Q₂ d) (intw K G Q₁ p) hex₁).X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective _).mp (projective_tprod σ Q₂))
  have hI : HasProjectiveDimensionLT (tensorSC σ (intw K G Q₂ d) (intw K G Q₁ p) hex₁).X₃ 2 :=
    (hS₁.hasProjectiveDimensionLT_X₃_iff 0 hP₁).mpr hP₂
  -- second short exact sequence
  let I := augIdeal K G
  have hex₂ : Function.Exact (intw K G I I.subtype) (augIntw (K := K) (G := G)) := by
    intro y
    constructor
    · intro hy
      refine ⟨⟨y, ?_⟩, rfl⟩
      have : ULift.up ((MonoidAlgebra.lift K K G 1 : MonoidAlgebra K G →ₐ[K] K) y) = 0 := hy
      exact (mem_augIdeal y).mpr (congrArg ULift.down this)
    · rintro ⟨x, rfl⟩
      have hx : (MonoidAlgebra.lift K K G 1 : MonoidAlgebra K G →ₐ[K] K) x = 0 :=
        (mem_augIdeal _).mp x.2
      change ULift.up ((MonoidAlgebra.lift K K G 1 : MonoidAlgebra K G →ₐ[K] K) (x : _)) = 0
      rw [hx]
      rfl
  have hinj₂ : Function.Injective (intw K G I I.subtype) := Subtype.val_injective
  have hsurj₂ : Function.Surjective (augIntw (K := K) (G := G)) := fun c =>
    ⟨MonoidAlgebra.single 1 c.down, by
      change ULift.up _ = c
      simp⟩
  have hS₂ := shortExact_rTensor σ (intw K G I I.subtype) (augIntw (K := K) (G := G)) hex₂ hinj₂
    hsurj₂
  have hPR : Projective (tensorSC σ (intw K G I I.subtype) (augIntw (K := K) (G := G)) hex₂).X₂ :=
    (IsProjective.iff_projective _).mp (projective_tprod σ (MonoidAlgebra K G))
  have hT : HasProjectiveDimensionLT
      (tensorSC σ (intw K G I I.subtype) (augIntw (K := K) (G := G)) hex₂).X₃ 3 :=
    (hS₂.hasProjectiveDimensionLT_X₃_iff 1 hPR).mpr hI
  have h1 : HasProjectiveDimensionLT (ModuleCat.of (MonoidAlgebra K G) σ.asModule) 3 := by
    have := hT
    exact hasProjectiveDimensionLT_of_iso
      (X := (tensorSC σ (intw K G I I.subtype) (augIntw (K := K) (G := G)) hex₂).X₃)
      (isoOfEquiv (trivialTensorEquiv σ)) 3
  have := h1
  exact hasProjectiveDimensionLT_of_iso (isoRep K G M) 3

-- A length-one projective resolution of the augmentation ideal gives projective kernels for maps
-- from finite free modules to the group algebra.
theorem projective_ker_of_augResolution (h : AugResolution K G) (m : ℕ)
    (f : (Fin m → MonoidAlgebra K G) →ₗ[MonoidAlgebra K G] MonoidAlgebra K G) :
    Module.Projective (MonoidAlgebra K G) (LinearMap.ker f) :=
  projective_ker_of_pd m f (pd_lt_three h _)

private theorem extension_transfer {R : Type*} [Ring R]
    {A₀ A₁ A₂ M F₀ F₁ V : Type*} [AddCommMonoid A₀] [AddCommMonoid A₁] [AddCommMonoid A₂]
    [AddCommMonoid M] [AddCommGroup F₀] [AddCommGroup F₁] [AddCommGroup V]
    [Module R A₀] [Module R A₁] [Module R A₂] [Module R M] [Module R F₀] [Module R F₁]
    [Module R V] [Module.Projective R A₀] [Module.Projective R A₁] [Module.Projective R F₀]
    [Module.Projective R F₁]
    (d₂ : A₂ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₀) (ε : A₀ →ₗ[R] M)
    (hd₂ : Function.Injective d₂) (hA₁ : Function.Exact d₂ d₁) (hA₀ : Function.Exact d₁ ε)
    (hε : Function.Surjective ε)
    (f : F₁ →ₗ[R] F₀) (π : F₀ →ₗ[R] M) (hF₀ : Function.Exact f π) (hπ : Function.Surjective π)
    (hext : ∀ φ : A₂ →ₗ[R] V, ∃ θ : A₁ →ₗ[R] V, θ ∘ₗ d₂ = φ)
    (ψ : LinearMap.ker f →ₗ[R] V) :
    ∃ θ : F₁ →ₗ[R] V, θ ∘ₗ (LinearMap.ker f).subtype = ψ := by
  let P := LinearMap.ker f
  -- α : F → A
  obtain ⟨α₀, hα₀⟩ := Module.projective_lifting_property ε π hε
  have hα₁' : ∀ y : F₁, α₀ (f y) ∈ LinearMap.range d₁ := fun y => by
    rw [← hA₀.linearMap_ker_eq, LinearMap.mem_ker, ← LinearMap.comp_apply, hα₀]
    exact hF₀.apply_apply_eq_zero y
  obtain ⟨α₁, hα₁⟩ := Module.projective_lifting_property (d₁.rangeRestrict)
    ((α₀ ∘ₗ f).codRestrict _ hα₁') (LinearMap.surjective_rangeRestrict _)
  have hα₁e : d₁ ∘ₗ α₁ = α₀ ∘ₗ f := by
    ext y
    have := congrArg Subtype.val (LinearMap.congr_fun hα₁ y)
    simpa using this
  -- the image of `α₁` on `P` lies in the range of `d₂`
  have hα₂' : ∀ p : P, α₁ p ∈ LinearMap.range d₂ := fun p => by
    rw [← hA₁.linearMap_ker_eq, LinearMap.mem_ker, ← LinearMap.comp_apply, hα₁e,
      LinearMap.comp_apply, LinearMap.mem_ker.mp p.2, map_zero]
  let e₂ : A₂ ≃ₗ[R] LinearMap.range d₂ := LinearEquiv.ofInjective d₂ hd₂
  let α₂ : P →ₗ[R] A₂ := e₂.symm.toLinearMap ∘ₗ (α₁ ∘ₗ P.subtype).codRestrict _ hα₂'
  have hα₂e : d₂ ∘ₗ α₂ = α₁ ∘ₗ P.subtype := by
    ext p
    have := e₂.apply_symm_apply ⟨α₁ p, hα₂' p⟩
    have h2 : d₂ (α₂ p) = (e₂ (α₂ p) : A₁) := rfl
    simp only [LinearMap.comp_apply]
    rw [h2]
    exact congrArg Subtype.val this
  -- β : A → F
  obtain ⟨β₀, hβ₀⟩ := Module.projective_lifting_property π ε hπ
  have hβ₁' : ∀ y : A₁, β₀ (d₁ y) ∈ LinearMap.range f := fun y => by
    rw [← hF₀.linearMap_ker_eq, LinearMap.mem_ker, ← LinearMap.comp_apply, hβ₀]
    exact hA₀.apply_apply_eq_zero y
  obtain ⟨β₁, hβ₁⟩ := Module.projective_lifting_property (f.rangeRestrict)
    ((β₀ ∘ₗ d₁).codRestrict _ hβ₁') (LinearMap.surjective_rangeRestrict _)
  have hβ₁e : f ∘ₗ β₁ = β₀ ∘ₗ d₁ := by
    ext y
    have := congrArg Subtype.val (LinearMap.congr_fun hβ₁ y)
    simpa using this
  have hβ₂' : ∀ z : A₂, β₁ (d₂ z) ∈ P := fun z => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hβ₁e, LinearMap.comp_apply,
      hA₁.apply_apply_eq_zero, map_zero]
  let β₂ : A₂ →ₗ[R] P := (β₁ ∘ₗ d₂).codRestrict _ hβ₂'
  -- homotopy
  have hh₀' : ∀ y : F₀, β₀ (α₀ y) - y ∈ LinearMap.range f := fun y => by
    rw [← hF₀.linearMap_ker_eq, LinearMap.mem_ker]
    have h1 : π (β₀ (α₀ y)) = π y := by
      rw [← LinearMap.comp_apply π β₀, hβ₀, ← LinearMap.comp_apply ε α₀, hα₀]
    have h2 : π (β₀ (α₀ y) - y) + π y = π y := by
      rw [← map_add, sub_add_cancel, h1]
    have h3 : π y + (-1 : R) • π y = 0 := by
      rw [← one_smul R (π y), smul_smul, mul_one, ← add_smul, add_neg_cancel, zero_smul]
    calc π (β₀ (α₀ y) - y) = π (β₀ (α₀ y) - y) + (π y + (-1 : R) • π y) := by rw [h3, add_zero]
      _ = π y + (-1 : R) • π y := by rw [← add_assoc, h2]
      _ = 0 := h3
  obtain ⟨h₀, hh₀⟩ := Module.projective_lifting_property (f.rangeRestrict)
    ((β₀ ∘ₗ α₀ - LinearMap.id).codRestrict _ hh₀') (LinearMap.surjective_rangeRestrict _)
  have hh₀e : ∀ y, f (h₀ y) = β₀ (α₀ y) - y := fun y => by
    have := congrArg Subtype.val (LinearMap.congr_fun hh₀ y)
    simpa using this
  have hh₁' : ∀ y : F₁, β₁ (α₁ y) - y - h₀ (f y) ∈ P := fun y => by
    rw [LinearMap.mem_ker, map_sub, map_sub, hh₀e, ← LinearMap.comp_apply f β₁, hβ₁e,
      LinearMap.comp_apply, ← LinearMap.comp_apply d₁ α₁, hα₁e, LinearMap.comp_apply]
    abel
  let h₁ : F₁ →ₗ[R] P :=
    (β₁ ∘ₗ α₁ - LinearMap.id - h₀ ∘ₗ f).codRestrict _ hh₁'
  have hkey : ∀ p : P, β₂ (α₂ p) = p + h₁ p := fun p => by
    apply Subtype.ext
    change β₁ (d₂ (α₂ p)) = (p : F₁) + (β₁ (α₁ p) - p - h₀ (f p))
    rw [← LinearMap.comp_apply d₂ α₂, hα₂e, LinearMap.comp_apply, LinearMap.mem_ker.mp p.2,
      map_zero, sub_zero, Submodule.subtype_apply]
    abel
  -- the extension
  obtain ⟨θ', hθ'⟩ := hext (ψ ∘ₗ β₂)
  refine ⟨θ' ∘ₗ α₁ - ψ ∘ₗ h₁, ?_⟩
  ext p
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Submodule.subtype_apply]
  have h1 : α₁ (p : F₁) = d₂ (α₂ p) := (LinearMap.congr_fun hα₂e p).symm
  have h2 : θ' (d₂ (α₂ p)) = ψ (β₂ (α₂ p)) := LinearMap.congr_fun hθ' (α₂ p)
  rw [h1, h2, hkey, map_add, add_sub_cancel_right]

section Diagonal

variable {K : Type u} {G : Type v} [Field K] [Group G]

open Representation MonoidAlgebra

-- Given an exact sequence 0 → Q₂ → K[G]^n → I → 0 for the augmentation ideal I, if maps to V
-- extend along Q₂ → K[G]^n after every diagonal tensor product, then maps to V from the kernel
-- of a map K[G]^m → K[G] extend to K[G]^m.
theorem extension_of_diagonal {n : ℕ} {Q₂ : Type (max u v)} [AddCommGroup Q₂]
    [Module (MonoidAlgebra K G) Q₂] [Module K Q₂] [IsScalarTower K (MonoidAlgebra K G) Q₂]
    (d : Q₂ →ₗ[MonoidAlgebra K G] (Fin n → MonoidAlgebra K G))
    (p : (Fin n → MonoidAlgebra K G) →ₗ[MonoidAlgebra K G] augIdeal K G)
    (hd : Function.Injective d) (hp : Function.Surjective p) (hdp : Function.Exact d p)
    {V : Type*} [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    (hcore : ∀ (M : Type (max u v)) [AddCommGroup M] [Module (MonoidAlgebra K G) M] [Module K M]
      [IsScalarTower K (MonoidAlgebra K G) M]
      (φ : ((rep K G Q₂).tprod (rep K G M)).asModule →ₗ[MonoidAlgebra K G] V),
      ∃ θ : ((rep K G (Fin n → MonoidAlgebra K G)).tprod (rep K G M)).asModule
        →ₗ[MonoidAlgebra K G] V,
        θ ∘ₗ toLin ((intw K G Q₂ d).rTensor (rep K G M)) = φ)
    (m : ℕ) (f : (Fin m → MonoidAlgebra K G) →ₗ[MonoidAlgebra K G] MonoidAlgebra K G)
    (ψ : LinearMap.ker f →ₗ[MonoidAlgebra K G] V) :
    ∃ θ : (Fin m → MonoidAlgebra K G) →ₗ[MonoidAlgebra K G] V,
      θ ∘ₗ (LinearMap.ker f).subtype = ψ := by
  have hd₂ := toLin_rTensor_injective (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))
    (intw K G Q₂ d) hd
  have hexP := toLin_rTensor_exact (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))
    (intw K G Q₂ d) (intw K G (Fin n → MonoidAlgebra K G) p) hdp hp
  have hsP := toLin_rTensor_surjective (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))
    (intw K G (Fin n → MonoidAlgebra K G) p) hp
  have hexAug : Function.Exact (intw K G (augIdeal K G) (augIdeal K G).subtype)
      (augIntw (K := K) (G := G)) := by
    intro y
    constructor
    · intro hy
      refine ⟨⟨y, ?_⟩, rfl⟩
      have : ULift.up ((MonoidAlgebra.lift K K G 1 : MonoidAlgebra K G →ₐ[K] K) y) = 0 := hy
      exact (mem_augIdeal y).mpr (congrArg ULift.down this)
    · rintro ⟨x, rfl⟩
      have hx : (MonoidAlgebra.lift K K G 1 : MonoidAlgebra K G →ₐ[K] K) x = 0 :=
        (mem_augIdeal _).mp x.2
      change ULift.up ((MonoidAlgebra.lift K K G 1 : MonoidAlgebra K G →ₐ[K] K) (x : _)) = 0
      rw [hx]
      rfl
  have hsAug : Function.Surjective (augIntw (K := K) (G := G)) := fun c =>
    ⟨MonoidAlgebra.single 1 c.down, by
      change ULift.up _ = c
      simp⟩
  have hJ := toLin_rTensor_injective (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))
    (intw K G (augIdeal K G) (augIdeal K G).subtype) Subtype.val_injective
  have hexJ := toLin_rTensor_exact (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))
    _ _ hexAug hsAug
  have hsE := toLin_rTensor_surjective (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))
    _ hsAug
  -- the composite `D(K[G]^X) → D(K[G])`
  have hA₁ := hexP.comp_injective _ hJ (map_zero _)
  have hA₀ : Function.Exact
      (toLin ((intw K G (augIdeal K G) (augIdeal K G).subtype).rTensor
          (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))) ∘ₗ
        toLin ((intw K G (Fin n → MonoidAlgebra K G) p).rTensor
          (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))))
      (toLin ((augIntw (K := K) (G := G)).rTensor
          (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f)))) := by
    intro y
    rw [hexJ y]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := hsP x
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl⟩
  -- the `F` side ends in the same module
  let e := (toLinEquiv (trivialTensorEquiv (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f)))).trans
    (eqv K G (MonoidAlgebra K G ⧸ LinearMap.range f)).symm
  have hF : Function.Exact f (e.symm.toLinearMap ∘ₗ (LinearMap.range f).mkQ) := by
    intro y
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    exact (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) y
  have hπ : Function.Surjective (e.symm.toLinearMap ∘ₗ (LinearMap.range f).mkQ) :=
    e.symm.surjective.comp (Submodule.mkQ_surjective _)
  have hP₀ := projective_tprod (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))
    (MonoidAlgebra K G)
  have hP₁ := projective_tprod (rep K G (MonoidAlgebra K G ⧸ LinearMap.range f))
    (Fin n → MonoidAlgebra K G)
  exact extension_transfer _ _ _ hd₂ hA₁ hA₀ hsE f _ hF hπ
    (hcore (MonoidAlgebra K G ⧸ LinearMap.range f)) ψ

end Diagonal

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal

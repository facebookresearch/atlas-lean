/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
import MathlibExt.Algebra.Homology.CyclicComplexHomology
import MathlibExt.Algebra.Homology.ShortComplex.CokernelSequence
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Derived global sections of a derived direct image of continuous coefficient modules

For a morphism of schemes `p : X ⟶ Y` and a topological commutative ring `E` with enough injectives
(`ModuleInjectives`), this module constructs `SectionsDerivedNormalization E p`: on bounded-below
complexes of modules over the continuous coefficient ring `E_X`, the right derived functor of
direct image along `p` followed by global sections on `Y` is derived direct image followed by
derived global sections, compatibly with the units of the derived functors.

Inverse image along `p` is not assumed to exist or to be exact. The comparison of underived global
sections, `SectionsPushforwardNormalization`, is an argument that the construction does not use.
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry
open ContinuousAdicRingModules AdicRingedSiteOperations AdicDerivedCompactSupports
open ProEtaleCohomologyFunctoriality (baseChange)
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe v u v' u'

section Cotorsion

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

/-- Multiplication by every nonzero integer is a monomorphism. -/
private def IsTorsionFree (P : A) : Prop := ∀ n : ℤ, n ≠ 0 → Mono (n • 𝟙 P)

/-- Morphisms to `M` extend along monomorphisms with torsion-free cokernel. -/
private def IsCotorsion (M : A) : Prop :=
  ∀ S : ShortComplex A, S.ShortExact → IsTorsionFree S.X₃ →
    ∀ f : S.X₁ ⟶ M, ∃ g : S.X₂ ⟶ M, S.f ≫ g = f

private theorem IsTorsionFree.of_mono {P Q : A} (h : IsTorsionFree Q) (i : P ⟶ Q) [Mono i] :
    IsTorsionFree P := fun n hn ↦ by
  have := h n hn
  exact mono_of_mono_fac (show (n • 𝟙 P) ≫ i = i ≫ (n • 𝟙 Q) by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id])

private theorem IsTorsionFree.map {P : A} (h : IsTorsionFree P) (F : A ⥤ B) [F.Additive]
    [F.PreservesMonomorphisms] : IsTorsionFree (F.obj P) := fun n hn ↦ by
  have := h n hn
  rw [← F.map_id, ← F.map_zsmul]
  infer_instance

private theorem IsCotorsion.exists_lift {S : ShortComplex A} (hS : S.ShortExact)
    (h : IsCotorsion S.X₁) {P : A} (hP : IsTorsionFree P) (f : P ⟶ S.X₃) :
    ∃ g : P ⟶ S.X₂, g ≫ S.g = f := by
  have := hS.epi_g
  obtain ⟨r, hr⟩ := h _ (hS.pull f) hP (𝟙 _)
  let σ := ShortComplex.Splitting.ofExactOfRetraction _ (hS.pull f).exact r hr inferInstance
  refine ⟨σ.s ≫ pullback.snd f S.g, ?_⟩
  rw [Category.assoc, ← pullback.condition]
  exact σ.s_g_assoc f

private theorem IsCotorsion.of_shortExact {S : ShortComplex A} (hS : S.ShortExact)
    (hA : ∀ M : A, ∃ (Q : A) (q : Q ⟶ M), Epi q ∧ IsTorsionFree Q)
    (h₁ : IsCotorsion S.X₁) (h₂ : IsCotorsion S.X₂) : IsCotorsion S.X₃ := by
  intro T hT hT₃ φ
  have := hT.mono_f
  have := hT.epi_g
  obtain ⟨Q, q, _, hQ⟩ := hA T.X₂
  -- The preimage of `T.X₁` in a torsion-free cover of `T.X₂`.
  let U : ShortComplex A := .mk (pullback.snd T.f q) (q ≫ T.g) (by
    rw [← pullback.condition_assoc, T.zero, comp_zero])
  have hU : U.ShortExact :=
    { exact := by
        have : Mono U.f := inferInstanceAs (Mono (pullback.snd T.f q))
        exact ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun k hk ↦
          ⟨pullback.lift (hT.exact.lift (k ≫ q) ((Category.assoc _ _ _).trans hk)) k (by simp),
            pullback.lift_snd _ _ _⟩)
      mono_f := inferInstanceAs (Mono (pullback.snd T.f q))
      epi_g := inferInstanceAs (Epi (q ≫ T.g)) }
  obtain ⟨ψ, hψ⟩ := h₁.exists_lift hS (hQ.of_mono (pullback.snd T.f q)) (pullback.fst T.f q ≫ φ)
  obtain ⟨χ, hχ⟩ := h₂ U hU hT₃ ψ
  have hker : kernel.ι q ≫ χ ≫ S.g = 0 := by
    have e : pullback.lift 0 (kernel.ι q) (by simp) ≫ pullback.snd T.f q = kernel.ι q :=
      pullback.lift_snd _ _ _
    rw [← e, Category.assoc, reassoc_of% hχ, hψ, pullback.lift_fst_assoc, zero_comp]
  refine ⟨Abelian.epiDesc q (χ ≫ S.g) hker, ?_⟩
  rw [← cancel_epi (pullback.fst T.f q), pullback.condition_assoc, Abelian.comp_epiDesc,
    reassoc_of% hχ, hψ]

private theorem IsCotorsion.of_adjunction {L : A ⥤ B} {G : B ⥤ A} (adj : L ⊣ G) [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] {M : B} (h : IsCotorsion M) :
    IsCotorsion (G.obj M) := by
  intro S hS hS₃ f
  obtain ⟨g, hg⟩ := h (S.map L) (hS.map_of_exact L) (hS₃.map L) ((adj.homEquiv _ _).symm f)
  refine ⟨adj.homEquiv _ _ g, ?_⟩
  rw [← adj.homEquiv_naturality_left]
  exact (congrArg _ hg).trans (Equiv.apply_symm_apply _ _)

end Cotorsion

section Adapted

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] (P : A → Prop)

private theorem acyclic_map_of_adapted (hzero : ∀ Z : A, IsZero Z → P Z)
    (hcoker : ∀ S : ShortComplex A, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hF : ∀ S : ShortComplex A, S.ShortExact → P S.X₁ → (S.map F).ShortExact)
    (K : CochainComplex A ℤ) (n : ℤ) [K.IsStrictlyGE n] (hK : K.Acyclic) (hP : ∀ i, P (K.X i)) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  have hS (i : ℤ) := K.shortExact_mk_iCycles_toCycles i (i + 1) (by simp) (hK _)
  have hZ (i : ℤ) : P (K.cycles i) := by
    have hz (i : ℤ) (hi : i < n) : P (K.cycles i) :=
      hzero _ (IsZero.of_mono (K.iCycles i) (K.isZero_of_isStrictlyGE n i hi))
    obtain hi | hi := lt_or_ge i n
    · exact hz i hi
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = n - 1 + k := ⟨(i - (n - 1)).toNat, by lia⟩
      clear hi
      induction k with
      | zero => exact hz _ (by simp)
      | succ k hk =>
        rw [Nat.cast_succ, ← add_assoc]
        exact hcoker _ (hS _) hk (hP _)
  intro j
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp⟩
  have : Epi (F.map (K.toCycles i (i + 1))) := (hF _ (hS i) (hZ i)).epi_g
  have : Mono (F.map (K.iCycles (i + 1 + 1))) := (hF _ (hS (i + 1 + 1)) (hZ _)).mono_f
  rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp)]
  -- The complex and the image of the cycle sequence both map to `F(Zⁱ⁺¹) ⟶ F(Kⁱ⁺¹) ⟶ F(Kⁱ⁺²)`.
  let T : ShortComplex B := .mk (F.map (K.iCycles (i + 1))) (F.map (K.d (i + 1) (i + 1 + 1)))
    (by simp [← F.map_comp])
  refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₂ := T)
    (S₁ := ((F.mapHomologicalComplex (.up ℤ)).obj K).sc' i (i + 1) (i + 1 + 1))
    { τ₁ := F.map (K.toCycles i (i + 1)), τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁₂ := by simp [T, ← F.map_comp]
      comm₂₃ := by simp [T] }).2 ?_
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₂ := T)
    (S₁ := (ShortComplex.mk _ _ (K.iCycles_toCycles (i + 1) (i + 1 + 1))).map F)
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := F.map (K.iCycles (i + 1 + 1))
      comm₁₂ := by simp [T]
      comm₂₃ := by simp [T, ← F.map_comp] }).1 (hF _ (hS (i + 1)) (hZ _)).exact

/-- The unit of the right derived functor of `F` is an isomorphism on a bounded-below complex whose
terms lie in a class that contains the injectives, is stable under cokernels of monomorphisms, and
on whose short exact sequences `F` is exact. -/
private theorem isIso_unit_of_adapted [EnoughInjectives A] (hinj : ∀ I : A, Injective I → P I)
    (hcoker : ∀ S : ShortComplex A, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hF : ∀ S : ShortComplex A, S.ShortExact → P S.X₁ → (S.map F).ShortExact)
    (K : CochainComplex.Plus A) (hK : ∀ n, P (K.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, _⟩ := K.property
  obtain ⟨L, i, _, _, hL, _⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective K.obj (n - 1) n
  let S : ShortComplex (CochainComplex A ℤ) := .mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hSn (m : ℤ) : (S.map (HomologicalComplex.eval A (.up ℤ) m)).ShortExact := hS.map_of_exact _
  have : (cokernel i).IsStrictlyGE (n - 1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro m hm
    have := (hSn m).epi_g
    exact IsZero.of_epi (S.map (HomologicalComplex.eval A (.up ℤ) m)).g
      (L.isZero_of_isStrictlyGE (n - 1) m hm)
  have hFC := acyclic_map_of_adapted F P (fun Z hZ ↦ hinj Z hZ.injective) hcoker hF (cokernel i)
    (n - 1) (hS.acyclic_X₃ ‹_›) (fun m ↦ hcoker _ (hSn m) (hK m) (hinj _ (hL m)))
  have hFS : (S.map (F.mapHomologicalComplex (.up ℤ))).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun m ↦ hF _ (hSn m) (hK m))
  have hFi : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map i) := hFS.quasiIso_f_iff.2 hFC
  let L' : CochainComplex.Plus (InjectiveObject A) :=
    ⟨HomologicalComplex.liftObjectProperty _ L hL, n - 1, by
      rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]⟩
  let i' : K ⟶ (InjectiveObject.ι A).mapCochainComplexPlus.obj L' := ObjectProperty.homMk i
  have : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i')) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso B) _ hFi
  have : IsIso (DerivedCategory.Plus.Q.map i') :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso A) i' ‹QuasiIso i›
  have h : DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i') ≫
      F.rightDerivedFunctorPlusUnit.app _ = F.rightDerivedFunctorPlusUnit.app K ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i') :=
    F.rightDerivedFunctorPlusUnit.naturality i'
  exact IsIso.of_isIso_fac_right h.symm

end Adapted

section Tensor

variable {C : Type u'} [Category.{v'} C] {R : Cᵒᵖ ⥤ RingCat.{u}}

variable (R) in
/-- The presheaf of abelian groups `U ↦ R(U) ⊗[ℤ] M(U)`. -/
private def tensorPresheaf (M : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := .of (R.obj U ⊗[ℤ] M.obj U)
  map f := AddCommGrpCat.ofHom (TensorProduct.map (R.map f).hom.toAddMonoidHom.toIntLinearMap
    (M.map f).hom.toIntLinearMap).toAddMonoidHom
  map_id U := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul r m => simp
    | add x y hx hy => simp_all
  map_comp f g := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul r m => simp
    | add x y hx hy => simp_all

private instance tensorPresheafModule (M : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (U : Cᵒᵖ) :
    Module (R.obj U) ((tensorPresheaf R M).obj U) :=
  inferInstanceAs (Module (R.obj U) (R.obj U ⊗[ℤ] M.obj U))

private theorem tensorPresheaf_ext {M : Cᵒᵖ ⥤ AddCommGrpCat.{u}} {U : Cᵒᵖ} {G : Type*}
    [AddCommGroup G] {f g : (tensorPresheaf R M).obj U →+ G}
    (h : ∀ (r : R.obj U) (m : M.obj U), f (r ⊗ₜ[ℤ] m) = g (r ⊗ₜ[ℤ] m)) : f = g :=
  AddMonoidHom.ext fun x ↦ TensorProduct.inductionOn (motive := fun x ↦ f x = g x) x h
    fun x y hx hy ↦ (map_add f x y).trans ((congrArg₂ _ hx hy).trans (map_add g x y).symm)

variable (R) in
/-- The presheaf of `R`-modules `U ↦ R(U) ⊗[ℤ] M(U)`. -/
private def tensorObj (M : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : PresheafOfModules.{u} R :=
  .ofPresheaf (tensorPresheaf R M) fun _ _ f r x ↦ DFunLike.congr_fun
    (f := ((tensorPresheaf R M).map f).hom.comp (DistribSMul.toAddMonoidHom _ r))
    (g := (DistribSMul.toAddMonoidHom _ (R.map f r)).comp ((tensorPresheaf R M).map f).hom)
    (tensorPresheaf_ext fun s m ↦ congrArg (· ⊗ₜ[ℤ] M.map f m) (map_mul (R.map f).hom r s)) x

/-- The `R`-linear map `r ⊗ m ↦ r • f m` given by an additive map `f`. -/
private def tensorDesc {M : Cᵒᵖ ⥤ AddCommGrpCat.{u}} {N : PresheafOfModules.{u} R}
    (f : M ⟶ (PresheafOfModules.toPresheaf R).obj N) : tensorObj R M ⟶ N :=
  let L (U : Cᵒᵖ) : R.obj U ⊗[ℤ] M.obj U →ₗ[R.obj U] N.presheaf.obj U :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton (R.obj U)
      (M.obj U →ₗ[ℤ] N.presheaf.obj U) (f.app U).hom.toIntLinearMap)
  PresheafOfModules.homMk (M₁ := tensorObj R M)
    { app U := AddCommGrpCat.ofHom (L U).toAddMonoidHom
      naturality U V g := AddCommGrpCat.hom_ext (tensorPresheaf_ext fun r m ↦ by
        have h : f.app V (M.map g m) = N.map g (f.app U m) := congr($(f.naturality g) m)
        exact (congrArg (fun y : N.obj V ↦ R.map g r • y) h).trans
          (N.map_smul g r (f.app U m)).symm) }
    fun U ↦ map_smul (L U)

/-- The `R`-linear map `r ⊗ a ↦ r ⊗ i a`. -/
private def tensorMap {A B : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (i : A ⟶ B) :
    tensorObj R A ⟶ tensorObj R B :=
  let L (U : Cᵒᵖ) := (i.app U).hom.toIntLinearMap.baseChange (R.obj U)
  PresheafOfModules.homMk (M₁ := tensorObj R A) (M₂ := tensorObj R B)
    { app U := AddCommGrpCat.ofHom (L U).toAddMonoidHom
      naturality _ _ g := AddCommGrpCat.hom_ext (tensorPresheaf_ext fun r m ↦
        congrArg (R.map g r ⊗ₜ[ℤ] ·) congr($(i.naturality g) m)) }
    fun U ↦ map_smul (L U)

/-- The additive map `m ↦ 1 ⊗ m`. -/
private def tensorUnit (M : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    M ⟶ (PresheafOfModules.toPresheaf R).obj (tensorObj R M) where
  app U := AddCommGrpCat.ofHom (Y := R.obj U ⊗[ℤ] M.obj U)
    (TensorProduct.mk ℤ (R.obj U) (M.obj U) 1).toAddMonoidHom
  naturality U V g := by
    ext x
    exact congrArg (· ⊗ₜ[ℤ] M.map g x) (map_one (R.map g).hom).symm

private theorem tensorUnit_desc {M : Cᵒᵖ ⥤ AddCommGrpCat.{u}} {N : PresheafOfModules.{u} R}
    (f : M ⟶ (PresheafOfModules.toPresheaf R).obj N) :
    tensorUnit M ≫ (PresheafOfModules.toPresheaf R).map (tensorDesc f) = f := by
  ext U x
  exact one_smul (R.obj U) (α := N.obj U) (f.app U x)

private theorem tensorUnit_map {A B : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (i : A ⟶ B) :
    tensorUnit A ≫ (PresheafOfModules.toPresheaf R).map (tensorMap i) = i ≫ tensorUnit B := by
  ext U x
  rfl

private theorem mono_tensorMap {A B P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (i : A ⟶ B) (g : B ⟶ P)
    (hi : ∀ U, Function.Injective (i.app U)) (hig : ∀ U, Function.Exact (i.app U) (g.app U))
    (hP : ∀ U, Module.IsTorsionFree ℤ (P.obj U)) : Mono (tensorMap (R := R) i) := by
  refine PresheafOfModules.mono_of_injective fun U ↦ ?_
  have := hP U
  let g' := (g.app U).hom.toIntLinearMap
  exact LinearMap.lTensor_injective_of_exact_of_flat g'.rangeRestrict g'.surjective_rangeRestrict
    (i.app U).hom.toIntLinearMap (hi U) (fun x ↦ Subtype.ext_iff.trans (hig U x)) (R.obj U)

/-- Additive maps to an injective presheaf of modules extend along injections whose cokernel embeds
in a presheaf of torsion-free groups. -/
private theorem exists_extension (N : PresheafOfModules.{u} R) [Injective N]
    {A B P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (i : A ⟶ B) (g : B ⟶ P)
    (hi : ∀ U, Function.Injective (i.app U)) (hig : ∀ U, Function.Exact (i.app U) (g.app U))
    (hP : ∀ U, Module.IsTorsionFree ℤ (P.obj U))
    (f : A ⟶ (PresheafOfModules.toPresheaf R).obj N) :
    ∃ f' : B ⟶ (PresheafOfModules.toPresheaf R).obj N, i ≫ f' = f := by
  have := mono_tensorMap (R := R) i g hi hig hP
  refine ⟨tensorUnit B ≫ (PresheafOfModules.toPresheaf R).map
    (Injective.factorThru (tensorDesc f) (tensorMap i)), ?_⟩
  rw [← Category.assoc, ← tensorUnit_map, Category.assoc, ← Functor.map_comp,
    Injective.comp_factorThru, tensorUnit_desc]

end Tensor

section Sites

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u}]

private theorem isTorsionFree_iff (G : AddCommGrpCat.{u}) :
    IsTorsionFree G ↔ Module.IsTorsionFree ℤ G := by
  have h (n : ℤ) (x : G) : (n • 𝟙 G) x = n • x := by simp
  simp only [Module.isTorsionFree_iff_smul_eq_zero, IsTorsionFree, AddCommGrpCat.mono_iff_injective,
    injective_iff_map_eq_zero, h]
  exact forall_congr' fun n ↦ ⟨fun H x hx ↦ or_iff_not_imp_left.2 fun hn ↦ H hn x hx,
    fun H hn x hx ↦ (H x hx).resolve_left hn⟩

private theorem isTorsionFree_sheafify (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : ∀ U, Module.IsTorsionFree ℤ (P.obj U)) :
    IsTorsionFree ((presheafToSheaf J AddCommGrpCat.{u}).obj P) := by
  refine IsTorsionFree.map (fun n hn ↦ ?_) (presheafToSheaf J AddCommGrpCat.{u})
  have (U : Cᵒᵖ) : Mono ((n • 𝟙 P).app U) := (isTorsionFree_iff _).2 (h U) n hn
  exact NatTrans.mono_of_mono_app _

/-- Every abelian sheaf is a quotient of a torsion-free one. -/
private theorem exists_epi_isTorsionFree (M : Sheaf J AddCommGrpCat.{u}) :
    ∃ (Q : Sheaf J AddCommGrpCat.{u}) (q : Q ⟶ M), Epi q ∧ IsTorsionFree Q := by
  let c : M.obj ⋙ forget AddCommGrpCat.{u} ⋙ AddCommGrpCat.free ⟶ M.obj :=
    Functor.whiskerLeft M.obj AddCommGrpCat.adj.counit
  have (U : Cᵒᵖ) : Epi (c.app U) :=
    inferInstanceAs (Epi (AddCommGrpCat.adj.counit.app (M.obj.obj U)))
  have : Epi c := NatTrans.epi_of_epi_app _
  refine ⟨_, (presheafToSheaf J AddCommGrpCat.{u}).map c ≫
    (sheafificationAdjunction J AddCommGrpCat.{u}).counit.app M, inferInstance,
    isTorsionFree_sheafify _ fun U ↦ ?_⟩
  let e := FreeAbelianGroup.equivFinsupp (M.obj.obj U)
  exact e.injective.moduleIsTorsionFree e (map_zsmul e)

private theorem exact_app {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact)
    (U : Cᵒᵖ) : Function.Injective (S.f.hom.app U) ∧
      Function.Exact (S.f.hom.app U) (S.g.hom.app U) := by
  let F := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (CategoryTheory.evaluation _ _).obj U
  have := hS.mono_f
  exact ⟨(AddCommGrpCat.mono_iff_injective (F.map S.f)).1 inferInstance,
    (S.map F).ab_exact_iff_function_exact.1
      (hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance)⟩

/-- Sections over a terminal object lift along an epimorphism of abelian sheaves whose kernel is
cotorsion. -/
private theorem surjective_app {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact)
    (h : IsCotorsion S.X₁) {T : C} (hT : IsTerminal T) :
    Function.Surjective (S.g.hom.app (op T)) := by
  intro x
  -- The section `x` is a map from the constant sheaf `ℤ`.
  let adj := constantSheafAdj J AddCommGrpCat.{u} hT
  let Z : AddCommGrpCat.{u} := .of (ULift.{u} ℤ)
  have hZ : IsTorsionFree ((constantSheaf J AddCommGrpCat.{u}).obj Z) :=
    isTorsionFree_sheafify ((Functor.const Cᵒᵖ).obj Z) fun _ ↦
      AddEquiv.ulift.injective.moduleIsTorsionFree (R := ℤ) (M := ULift.{u} ℤ) (N := ℤ) _
        fun _ _ ↦ rfl
  let z : Z ⟶ S.X₃.obj.obj (op T) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ x).comp AddEquiv.ulift.toAddMonoidHom)
  obtain ⟨g, hg⟩ := h.exists_lift hS hZ ((adj.homEquiv Z S.X₃).symm z)
  have e : adj.homEquiv Z S.X₂ g ≫ S.g.hom.app (op T) = z := by
    refine (adj.homEquiv_naturality_right g S.g).symm.trans ?_
    rw [hg, Equiv.apply_symm_apply]
  exact ⟨adj.homEquiv Z S.X₂ g ⟨1⟩, congr($e ⟨1⟩).trans (one_zsmul x)⟩

variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}] {R : Sheaf J RingCat.{u}}

private theorem shortExact_toSheaf {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact) :
    (S.map (SheafOfModules.toSheaf R)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance
      mono_f := inferInstanceAs (Mono ((SheafOfModules.toSheaf R).map S.f))
      epi_g := SheafOfModules.epi_toSheaf_map_of_epi S.g }

/-- The abelian sheaf underlying an injective sheaf of modules is cotorsion. -/
private theorem isCotorsion_toSheaf (I : SheafOfModules.{u} R) [Injective I] :
    IsCotorsion ((SheafOfModules.toSheaf R).obj I) := by
  intro S hS hS₃ f
  have := (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).map_injective I inferInstance
  have hX₃ (U : Cᵒᵖ) : Module.IsTorsionFree ℤ (S.X₃.obj.obj U) := (isTorsionFree_iff _).1
    (hS₃.map (sheafToPresheaf J AddCommGrpCat.{u} ⋙ (CategoryTheory.evaluation _ _).obj U))
  obtain ⟨g, hg⟩ := exists_extension
    ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj I)
    S.f.hom S.g.hom (fun U ↦ (exact_app hS U).1) (fun U ↦ (exact_app hS U).2) hX₃ f.hom
  exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

end Sites

section ProEtale

variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]

private theorem preservesFiniteLimits_pullback {X Y : Scheme.{0}} (p : X ⟶ Y) :
    PreservesFiniteLimits (Functor.sheafPullbackConstruction.sheafPullback (baseChange p)
      AddCommGrpCat.{1} (ProEt.topology Y) (ProEt.topology X)) := by
  have : PreservesFiniteLimits ((baseChange p).op.lan :
      (Y.ProEtᵒᵖ ⥤ AddCommGrpCat.{1}) ⥤ (X.ProEtᵒᵖ ⥤ AddCommGrpCat.{1})) := by
    refine ProEtaleCohomologyFunctoriality.flatLanExact (E := AddCommGrpCat.{1}) (baseChange p)
      fun V ↦ ?_
    have := IsFiltered.of_equivalence (structuredArrowOpEquivalence (baseChange p) V.unop)
    have := preservesFilteredColimitsOfSize_of_univLE.{1, 1, 0, 1} (forget AddCommGrpCat.{1})
    infer_instance
  infer_instance

private theorem isCotorsion_pushforward {X Y : Scheme.{0}} (p : X ⟶ Y) (I : ModuleSheaf E X)
    [Injective I] :
    IsCotorsion ((SheafOfModules.toSheaf (coefficientRing E Y)).obj ((pushforward E p).obj I)) := by
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (baseChange p)
    AddCommGrpCat.{1} (ProEt.topology Y) (ProEt.topology X)
  have := preservesFiniteLimits_pullback p
  have := adj.isLeftAdjoint
  have : ((baseChange p).sheafPushforwardContinuous AddCommGrpCat.{1} (ProEt.topology Y)
    (ProEt.topology X)).Additive := { map_add := rfl }
  have := adj.left_adjoint_additive
  exact (isCotorsion_toSheaf I).of_adjunction adj

private theorem shortExact_sections (X : Scheme.{0}) {S : ShortComplex (ModuleSheaf E X)}
    (hS : S.ShortExact)
    (h : IsCotorsion ((SheafOfModules.toSheaf (coefficientRing E X)).obj S.X₁)) :
    (S.map (sections E X)).ShortExact := by
  have hS' := shortExact_toSheaf hS
  obtain ⟨hf, hfg⟩ := exact_app hS' (op (⊤_ X.ProEt))
  exact
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ (hfg x).1 hx
      mono_f := (ModuleCat.mono_iff_injective _).2 hf
      epi_g := (ModuleCat.epi_iff_surjective _).2
        (surjective_app hS' h (terminalIsTerminal (C := X.ProEt))) }

/-- The unit of derived global sections on `Y` is an isomorphism on the direct image of a
bounded-below complex of injective modules. -/
private theorem isIso_sections_unit {X Y : Scheme.{0}} (p : X ⟶ Y) [ModuleInjectives E]
    (K : CochainComplex.Plus (InjectiveObject (ModuleSheaf E X))) :
    IsIso ((sections E Y).rightDerivedFunctorPlusUnit.app
      ((pushforward E p).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj K))) :=
  isIso_unit_of_adapted (sections E Y)
    (fun M ↦ IsCotorsion ((SheafOfModules.toSheaf (coefficientRing E Y)).obj M))
    (fun I _ ↦ isCotorsion_toSheaf I)
    (fun _ hS ↦ IsCotorsion.of_shortExact (shortExact_toSheaf hS) exists_epi_isTorsionFree)
    (fun _ hS ↦ shortExact_sections E Y hS) _
    (fun n ↦ isCotorsion_pushforward E p (K.obj.X n).obj)

end ProEtale

/-- Derived global sections of a derived direct image. -/
@[instance_reducible, nolint unusedArguments] -- The unused argument: see the module docstring.
def sectionsDerivedNormalization (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X Y : Scheme} (p : X ⟶ Y) [ModuleInjectives E]
    [SectionsPushforwardNormalization E p] : SectionsDerivedNormalization E p := by
  let F := pushforward E p
  let S := sections E Y
  let δ := Functor.natTransOfIsRightDerivedFunctorComp
    (Iso.refl (F.mapCochainComplexPlus ⋙ S.mapCochainComplexPlus)) DerivedCategory.Plus.Q
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso (ModuleSheaf E X))
    F.rightDerivedFunctorPlusUnit S.rightDerivedFunctorPlusUnit
    (F ⋙ S).rightDerivedFunctorPlusUnit
  have : IsIso δ := by
    refine (NatTrans.isIso_iff_isIso_app δ).2 fun Z ↦ ?_
    obtain ⟨n, hn⟩ := Z.property
    have : Z.IsGE n := ⟨hn.ge⟩
    obtain ⟨K, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Z n
    rw [← NatTrans.isIso_app_iff_of_iso δ e]
    have := isIso_sections_unit E p K
    exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ _
  let c := asIso δ
  refine ⟨c, fun K ↦ ?_⟩
  refine (Functor.comp_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ K).trans ?_
  exact (congrArg (· ≫ _) (DerivedCategory.Plus.Q.map_id _)).trans (Category.id_comp _)

end WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

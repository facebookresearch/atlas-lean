/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
import MathlibExt.Algebra.Homology.CyclicComplexHomology
import MathlibExt.Algebra.Homology.DerivedCategory.Opposite
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.Stability
import MathlibExt.RingTheory.Flat.KernelOfFlatSurjection

/-!
# Flat affine base change for relative perfect complexes
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources

noncomputable section
universe u
namespace MathlibExt.AlgebraicGeometry.SpaceFamily

variable {A A' B B' C : CommRingCat.{u}} {α : A ⟶ B}

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- Dualize `CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective` to
resolve a bounded-above complex without changing the upper bound. -/
private theorem projective_resolution {E : Type*} [Category* E] [Abelian E] [EnoughProjectives E]
    (K : CochainComplex E ℤ) (n : ℤ) (hn : ∀ i, n < i → IsZero (K.X i)) :
    ∃ (P : CochainComplex E ℤ) (f : P ⟶ K), (∀ i, n < i → IsZero (P.X i)) ∧
      (∀ i, Projective (P.X i)) ∧ QuasiIso f := by
  let e := CochainComplex.opEquivalence E
  let K' := e.functor.obj (Opposite.op K)
  have : K'.IsStrictlyGE (-n) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (hn (-i) (by omega)).op
  obtain ⟨L, a, ha, hp, hl⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    K' (-n)
  have h := DerivedCategory.Opposite.cochain_inverse_map_quasiIso E a ha
  refine ⟨(e.inverse.obj L).unop, (e.inverse.map a).unop ≫ (e.unitIso.app (Opposite.op K)).unop.hom,
    ?_, ?_, ?_⟩
  · intro i hi
    exact (L.isZero_of_isStrictlyGE (-n) (-i) (by omega)).unop
  · intro i
    exact inferInstanceAs (Projective (Opposite.unop (L.X (-i))))
  · exact (quasiIso_iff_comp_right _ _).mpr h

/-- Apply `CochainComplex.IsKProjective.Qh_map_bijective` and fullness of the quotient
to represent a derived morphism out of a K-projective complex by a cochain map. -/
private theorem represent {E : Type*} [Category* E] [Abelian E]
    {F K : CochainComplex E ℤ} (hF : F.IsKProjective)
    (a : DerivedCategory.Q.obj F ⟶ DerivedCategory.Q.obj K) :
    ∃ b : F ⟶ K, DerivedCategory.Q.map b = a := by
  let e := DerivedCategory.quotientCompQhIso E
  obtain ⟨b, hb⟩ := (CochainComplex.IsKProjective.Qh_map_bijective F
    ((HomotopyCategory.quotient _ _).obj K)).surjective (e.hom.app F ≫ a ≫ e.inv.app K)
  obtain ⟨c, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective b
  refine ⟨c, ?_⟩
  rw [← cancel_epi (e.hom.app F), ← e.hom.naturality, Functor.comp_map, hb,
    Category.assoc, Category.assoc, e.inv_hom_id_app, Category.comp_id]

/-- A pushout of `α` along some `A ⟶ A'`, with a flat map from its vertex to `C`
inducing both `f` and `β`. -/
@[expose] public def FlatRefinement (α : A ⟶ B) (β : A' ⟶ C) (f : B ⟶ C) : Prop :=
  ∃ (a : A ⟶ A') (B' : CommRingCat.{u}) (b : B ⟶ B') (c : A' ⟶ B') (d : B' ⟶ C),
    IsPushout α a b c ∧ RingHom.Flat d.hom ∧ b ≫ d = f ∧ c ≫ d = β

open CochainComplex HomologicalComplex
open scoped TensorProduct

section Cone

variable {E : Type*} [Category* E] [Abelian E] {K L : CochainComplex E ℤ} (a : K ⟶ L)

private theorem cone_exact (i : ℤ) (h : QuasiIsoAt a i) (h' : QuasiIsoAt a (i + 1)) :
    (mappingCone a).ExactAt i := by
  let T := mappingCone.triangle a
  have d := DerivedCategory.mappingCone_triangle_distinguished a
  have h₁ := homologyMap_exact₂_of_distTriang T d i
  have h₂ := homologyMap_exact₁_of_distTriang T d i (i + 1) rfl
  rw [exactAt_iff_isZero_homology]
  apply (homologyMap_exact₃_of_distTriang T d i (i + 1) rfl).isZero_of_both_zeros
  · exact h₁.epi_f_iff.mp (inferInstanceAs (Epi (homologyMap a i)))
  · exact h₂.mono_g_iff.mp (inferInstanceAs (Mono (homologyMap a (i + 1))))

private theorem quasi_cone (i : ℤ) (h : (mappingCone a).ExactAt (i - 1))
    (h' : (mappingCone a).ExactAt i) : QuasiIsoAt a i := by
  let T := mappingCone.triangle a
  have d := DerivedCategory.mappingCone_triangle_distinguished a
  have z := (exactAt_iff_isZero_homology _ _).mp h
  have z' := (exactAt_iff_isZero_homology _ _).mp h'
  have h₁ : Epi (homologyMap a i) :=
    (homologyMap_exact₂_of_distTriang T d i).epi_f (z'.eq_of_tgt _ _)
  have h₂ : Mono (homologyMap a i) :=
    (homologyMap_exact₁_of_distTriang T d (i - 1) i (sub_add_cancel i 1)).mono_g (z.eq_of_src _ _)
  exact (quasiIsoAt_iff_isIso_homologyMap a i).mpr (isIso_of_mono_of_epi _)

end Cone

private abbrev relFlat (α : A ⟶ B) (M : ModuleCat.{u} B) :=
  Module.Flat A ((ModuleCat.restrictScalars α.hom).obj M)

private theorem projective_flat (hα : RingHom.Flat α.hom) (M : ModuleCat.{u} B) (h : Projective M) :
    relFlat α M := by
  let := α.hom.toAlgebra
  let : Module A M := Module.compHom M α.hom
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun r m => rfl
  have : Module.Flat A B := hα
  exact Module.Flat.trans A B M

private theorem retract_sum {R : Type u} [CommRing R] {X Y Z : ModuleCat.{u} R}
    (a : Z ⟶ X) (b : X ⟶ Z) (c : Z ⟶ Y) (d : Y ⟶ Z)
    (e : a ≫ b + c ≫ d = 𝟙 Z) (ha : Module.Flat R X) (hc : Module.Flat R Y) : Module.Flat R Z := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro P Q _ _ _ _ f hf x y h
  have eq {M : ModuleCat.{u} R} (g : Z ⟶ M) (hg : Module.Flat R M) :
      g.hom.rTensor P x = g.hom.rTensor P y := by
    apply Module.Flat.lTensor_preserves_injective_linearMap f hf
    have w : (f.lTensor M).comp (g.hom.rTensor P) = (g.hom.rTensor Q).comp (f.lTensor Z) := by
      ext; rfl
    exact (DFunLike.congr_fun w x).trans ((congrArg (g.hom.rTensor Q) h).trans
      (DFunLike.congr_fun w y).symm)
  have w : (b.hom.rTensor P).comp (a.hom.rTensor P) + (d.hom.rTensor P).comp (c.hom.rTensor P) =
      LinearMap.id := by
    ext z p
    change (b (a z) ⊗ₜ[R] p) + (d (c z) ⊗ₜ[R] p) = z ⊗ₜ[R] p
    rw [← TensorProduct.add_tmul, show b (a z) + d (c z) = z from congr($e z)]
  have wx := DFunLike.congr_fun w x
  have wy := DFunLike.congr_fun w y
  dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at wx wy
  rw [eq a ha, eq c hc, wy] at wx
  exact wx.symm

private theorem cone_flat {K L : CochainComplex (ModuleCat.{u} B) ℤ} (a : K ⟶ L)
    (hK : ∀ i, relFlat α (K.X i)) (hL : ∀ i, relFlat α (L.X i)) (i : ℤ) :
    relFlat α ((mappingCone a).X i) := by
  let F := ModuleCat.restrictScalars.{u} α.hom
  refine retract_sum (F.map ((mappingCone.fst a).1.v i (i + 1) rfl))
    (F.map ((mappingCone.inl a).v (i + 1) i (by omega)))
    (F.map ((mappingCone.snd a).v i i (add_zero i))) (F.map ((mappingCone.inr a).f i))
    ?_ (hK _) (hL _)
  rw [← F.map_comp, ← F.map_comp, ← F.map_add, mappingCone.id_X, F.map_id]

/-- Transport `Module.Flat.kernel_of_surjective` across the identification of the first
term of a short exact sequence with the kernel of the second map. -/
private theorem flat_kernel {R : Type u} [CommRing R] {X Y Z : ModuleCat.{u} R}
    (i : X ⟶ Y) (p : Y ⟶ Z) (hi : Mono i) (hp : Epi p) (h : Function.Exact i.hom p.hom)
    (hY : Module.Flat R Y) (hZ : Module.Flat R Z) : Module.Flat R X := by
  have hker := Module.Flat.kernel_of_surjective p.hom ((ModuleCat.epi_iff_surjective p).mp hp)
  rw [h.linearMap_ker_eq] at hker
  exact Module.Flat.of_linearEquiv
    (LinearEquiv.ofInjective i.hom ((ModuleCat.mono_iff_injective i).mp hi))

section BaseChange

variable {a : A ⟶ A'} {b : B ⟶ B'} {c : A' ⟶ B'} (sq : IsPushout α a b c)

private def tensorSquare : ModuleCat.restrictScalars.{u} α.hom ⋙ ModuleCat.extendScalars a.hom ≅
    ModuleCat.extendScalars b.hom ⋙ ModuleCat.restrictScalars c.hom := by
  letI := α.hom.toAlgebra
  letI := a.hom.toAlgebra
  letI := b.hom.toAlgebra
  letI := c.hom.toAlgebra
  letI := (α ≫ b).hom.toAlgebra
  have : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A A' B' :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  have : Algebra.IsPushout A A' B B' := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  let h (M : ModuleCat.{u} B) : Module A M := Module.compHom M α.hom
  let l (M : ModuleCat.{u} B) := by
    letI := h M
    have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun r m => rfl
    exact (Algebra.IsPushout.cancelBaseChange A A' B B' M).symm.toModuleIso
  refine NatIso.ofComponents l ?_
  intro M N f
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  let := h M
  let := h N
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun r m => rfl
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun r m => rfl
  change (Algebra.IsPushout.cancelBaseChange A A' B B' N).symm (1 ⊗ₜ[A] f m) =
    (f.hom.baseChange B') ((Algebra.IsPushout.cancelBaseChange A A' B B' M).symm (1 ⊗ₜ[A] m))
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, Algebra.IsPushout.cancelBaseChange_symm_tmul]
  rfl

include sq in
private theorem square_flat (M : ModuleCat.{u} B) (hM : relFlat α M) :
    relFlat c ((ModuleCat.extendScalars b.hom).obj M) := by
  let := a.hom.toAlgebra
  have : Module.Flat A ((ModuleCat.restrictScalars α.hom).obj M) := hM
  exact Module.Flat.of_linearEquiv (M := A' ⊗[A] ((ModuleCat.restrictScalars α.hom).obj M))
    (((tensorSquare sq).app M).symm.toLinearEquiv)

include sq in
private theorem square_mono (X : ShortComplex (ModuleCat.{u} B)) (h : X.ShortExact)
    (h₃ : relFlat α X.X₃) : Mono ((ModuleCat.extendScalars b.hom).map X.f) := by
  let := a.hom.toAlgebra
  let Y := X.map (ModuleCat.restrictScalars α.hom)
  have hx := h.mono_f
  have hz := h.epi_g
  have hy : Y.ShortExact := h.map _
  have : Module.Flat A Y.X₃ := h₃
  have inj := LinearMap.lTensor_injective_of_exact_of_flat Y.g.hom hy.moduleCat_surjective_g Y.f.hom
    hy.moduleCat_injective_f
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact Y).mp hy.exact)
    A'
  have m : Mono ((ModuleCat.restrictScalars α.hom ⋙ ModuleCat.extendScalars a.hom).map X.f) :=
    (ModuleCat.mono_iff_injective _).mpr inj
  let e := tensorSquare sq
  have h' : Mono ((ModuleCat.extendScalars b.hom ⋙ ModuleCat.restrictScalars c.hom).map X.f) := by
    have h' : Mono (e.inv.app X.X₁ ≫ (ModuleCat.restrictScalars α.hom ⋙
        ModuleCat.extendScalars a.hom).map X.f ≫ e.hom.app X.X₂) := by infer_instance
    rw [e.hom.naturality, e.inv_hom_id_app_assoc] at h'
    exact h'
  exact (ModuleCat.mono_iff_injective _).mpr ((ModuleCat.mono_iff_injective
    ((ModuleCat.extendScalars b.hom ⋙ ModuleCat.restrictScalars c.hom).map X.f)).mp h')

private theorem flat_over {R S T M : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Flat S T] [Module.Flat R M] : Module.Flat R (T ⊗[S] M) := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro U V _ _ _ _ f hf
  let g := TensorProduct.AlgebraTensorModule.lTensor S M f
  have hg : Function.Injective g := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have e : ((g.lTensor T).restrictScalars R).comp
      ((TensorProduct.AlgebraTensorModule.assoc R S T T M U).toLinearMap.restrictScalars R) =
      ((TensorProduct.AlgebraTensorModule.assoc R S T T M V).toLinearMap.restrictScalars R).comp
        (f.lTensor (T ⊗[S] M)) := by
    apply TensorProduct.ext'
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul t m => rfl
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  intro x y hxy
  apply (TensorProduct.AlgebraTensorModule.assoc R S T T M U).injective
  apply Module.Flat.lTensor_preserves_injective_linearMap g hg
  exact (DFunLike.congr_fun e x).trans ((congrArg
    (TensorProduct.AlgebraTensorModule.assoc R S T T M V) hxy).trans (DFunLike.congr_fun e y).symm)

private theorem refine_flat {β : A' ⟶ C} {f : B ⟶ C}
    (hf : FlatRefinement α β f) (M : ModuleCat.{u} B) (hm : relFlat α M) :
    relFlat β ((ModuleCat.extendScalars f.hom).obj M) := by
  obtain ⟨a, D, b, c, d, sq, hd, rfl, rfl⟩ := hf
  let N := (ModuleCat.extendScalars b.hom).obj M
  have hn : relFlat c N := square_flat sq _ hm
  let := c.hom.toAlgebra
  let := d.hom.toAlgebra
  let := (c ≫ d).hom.toAlgebra
  let : Module A' N := Module.compHom N c.hom
  have : IsScalarTower A' D N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A' D C := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat D C := hd
  have : Module.Flat A' N := hn
  have h : relFlat (c ≫ d) ((ModuleCat.extendScalars d.hom).obj N) :=
    flat_over (R := A') (S := D) (T := C) (M := N)
  let i := (ModuleCat.restrictScalars (c ≫ d).hom).mapIso
    ((ModuleCat.extendScalarsComp b.hom d.hom).app M)
  exact (@Module.Flat.of_linearEquiv _ _ _ _ _ _ _ _ h i.toLinearEquiv)

private theorem refine_mono {β : A' ⟶ C} {f : B ⟶ C} (hf : FlatRefinement α β f)
    (X : ShortComplex (ModuleCat.{u} B)) (h : X.ShortExact) (h₃ : relFlat α X.X₃) :
    Mono ((ModuleCat.extendScalars f.hom).map X.f) := by
  obtain ⟨a, D, b, c, d, sq, hd, rfl, _⟩ := hf
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hd
  have := square_mono sq X h h₃
  let e := ModuleCat.extendScalarsComp.{u,u} b.hom d.hom
  have m : Mono (e.hom.app X.X₁ ≫ (ModuleCat.extendScalars b.hom ⋙
      ModuleCat.extendScalars d.hom).map X.f ≫ e.inv.app X.X₂) := by
    rw [Functor.comp_map]
    infer_instance
  rw [e.inv.naturality, e.hom_inv_id_app_assoc] at m
  exact m

end BaseChange

section Tail

variable (K : CochainComplex (ModuleCat.{u} B) ℤ)

private theorem cycles_flat (top m : ℤ) (ht : ∀ i, top < i → IsZero (K.X i))
    (hK : ∀ i, relFlat α (K.X i)) (hex : ∀ i, m ≤ i → K.ExactAt i)
    (i : ℤ) (hi : m ≤ i) : relFlat α (K.cycles i) := by
  let F := ModuleCat.restrictScalars.{u} α.hom
  by_cases h : top < i
  · have z := (ht i h).of_mono (K.iCycles i)
    have : Subsingleton (F.obj (K.cycles i)) :=
      ModuleCat.isZero_iff_subsingleton.mp (F.map_isZero z)
    exact inferInstanceAs (Module.Flat A (F.obj (K.cycles i)))
  · have e := K.shortExact_mk_iCycles_toCycles i (i + 1) rfl (hex _ (by omega))
    have s := e.map_of_exact F
    have h' := cycles_flat top m ht hK hex (i + 1) (by omega)
    exact flat_kernel _ _ s.mono_f s.epi_g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp s.exact) (hK i) h'
termination_by (top + 1 - i).toNat
decreasing_by omega

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- `Functor.additive_of_preservesBinaryBiproducts` for extension of scalars. -/
private instance extension_additive (f : B ⟶ C) :
    (ModuleCat.extendScalars.{u,u,u} f.hom).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

set_option maxHeartbeats 1000000 in
-- Checking the cycle inclusions under extension unfolds several scalar restrictions.
private theorem mapped_exact {β : A' ⟶ C} {f : B ⟶ C} (hf : FlatRefinement α β f)
    (top m : ℤ) (ht : ∀ i, top < i → IsZero (K.X i))
    (hK : ∀ i, relFlat α (K.X i)) (hex : ∀ i, m ≤ i → K.ExactAt i)
    (i : ℤ) (hi : m ≤ i) :
    (((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).obj K).ExactAt i := by
  let F := ModuleCat.extendScalars.{u,u,u} f.hom
  have e := K.shortExact_mk_iCycles_toCycles i (i + 1) rfl (hex _ (by omega))
  have e' := K.shortExact_mk_iCycles_toCycles (i + 1) (i + 1 + 1) rfl (hex _ (by omega))
  have flat := cycles_flat K top m ht hK hex (i + 1 + 1) (by omega)
  have mono := refine_mono hf _ e' flat
  have epi := epi_toCycles_of_exactAt (hex i hi) ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel i 1))
  have exact := e.exact.map_of_epi_of_preservesCokernel F e.epi_g inferInstance
  rw [exactAt_iff' _ (i - 1) i (i + 1) ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel i 1))
    ((ComplexShape.up ℤ).next_eq' rfl), ShortComplex.moduleCat_exact_iff]
  intro y hy
  have w (j l : ℤ) : F.map (K.toCycles j l) ≫ F.map (K.iCycles l) = F.map (K.d j l) := by
    rw [← F.map_comp, K.toCycles_i]
  have h : F.map (K.toCycles i (i + 1)) y = 0 := by
    apply (ModuleCat.mono_iff_injective (F.map (K.iCycles (i + 1)))).mp mono
    exact (congr($(w i (i + 1)) y)).trans (hy.trans (map_zero _).symm)
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp exact y h
  obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective (F.map (K.toCycles (i - 1) i))).mp inferInstance z
  exact ⟨u, (congr($(w (i - 1) i) u)).symm.trans
    ((congrArg (F.map (K.iCycles i)).hom hu).trans hz)⟩

private theorem mapped_quasi {β : A' ⟶ C} {f : B ⟶ C} (hf : FlatRefinement α β f)
    {L : CochainComplex (ModuleCat.{u} B) ℤ} (a : K ⟶ L)
    (top m : ℤ) (ht : ∀ i, top < i → IsZero (K.X i)) (ht' : ∀ i, top < i → IsZero (L.X i))
    (hK : ∀ i, relFlat α (K.X i)) (hL : ∀ i, relFlat α (L.X i))
    (h : ∀ i, m ≤ i → QuasiIsoAt a i) (i : ℤ) (hi : m < i) :
    QuasiIsoAt (((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).map a) i := by
  let F := ModuleCat.extendScalars.{u,u,u} f.hom
  have hc : ∀ n, top < n → IsZero ((mappingCone a).X n) := fun n hn =>
    (mappingCone.isZero_X_iff _ _).mpr ⟨ht _ (by omega), ht' n hn⟩
  have hex : ∀ n, m ≤ n → (mappingCone a).ExactAt n := fun n hn =>
    cone_exact a n (h n hn) (h _ (by omega))
  have he (n : ℤ) (hn : m ≤ n) := (mapped_exact (mappingCone a) hf top m hc
    (cone_flat a hK hL) hex n hn).of_iso (mappingCone.mapHomologicalComplexIso a F)
  exact quasi_cone _ i (he _ (by omega)) (he _ (by omega))

end Tail

private theorem derived_quasi {E : Type*} [Category* E] [Abelian E]
    {K L : CochainComplex E ℤ} (a : K ⟶ L) (n : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor E n).map (DerivedCategory.Q.map a)) ↔
      QuasiIsoAt a n := by
  let e := DerivedCategory.homologyFunctorFactors E n
  rw [quasiIsoAt_iff_isIso_homologyMap, ← isIso_comp_left_iff (e.hom.app K),
    ← DerivedCategory.homologyFunctorFactors_hom_naturality, isIso_comp_right_iff]

private def strict_extension (f : B ⟶ C) (P : StrictPerfectComplex B) : StrictPerfectComplex C where
  complex := ((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).obj P.complex
  lower := P.lower
  upper := P.upper
  outside i h := (ModuleCat.extendScalars f.hom).map_isZero (P.outside i h)
  finite i := by
    let := f.hom.toAlgebra
    have := P.finite i
    exact inferInstanceAs (Module.Finite C (C ⊗[B] P.complex.X i))
  projective i := by
    let := f.hom.toAlgebra
    have := P.projective i
    exact inferInstanceAs (Module.Projective C (C ⊗[B] P.complex.X i))

/-- Scalar extension of a bounded relative perfect complex across a flat refinement
of a base change is relatively perfect over the new base if the original chart is flat. -/
public theorem perfect_extension {β : A' ⟶ C} {f : B ⟶ C} (hα : RingHom.Flat α.hom)
    (hf : FlatRefinement α β f) (K : RelativePerfectComplex α) :
    ∃ P : RelativePerfectComplex β,
      P.complex =
        ((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).obj K.complex := by
  let F := ModuleCat.extendScalars.{u,u,u} f.hom
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K.complex
  refine ⟨⟨L, K.lower, K.upper, fun i h => F.map_isZero (K.outside i h), ?_,
    fun i => refine_flat hf _ (K.flat i), ?_⟩, rfl⟩
  · intro i
    let := f.hom.toAlgebra
    have := K.finitePresentation i
    exact inferInstanceAs (Module.FinitePresentation C (C ⊗[B] K.complex.X i))
  · intro m
    obtain ⟨P, a, ha⟩ := K.pseudoCoherent (m - 1)
    have : P.complex.IsStrictlyLE P.upper := (P.complex.isStrictlyLE_iff _).mpr
      (fun i hi => P.outside i (.inr hi))
    have hp (i) : Projective (P.complex.X i) := by have := P.projective i; infer_instance
    obtain ⟨b, rfl⟩ := represent (CochainComplex.isKProjective_of_projective P.complex P.upper) a
    let g := (F.mapHomologicalComplex (.up ℤ)).map b
    refine ⟨strict_extension f P, DerivedCategory.Q.map g, ?_⟩
    intro i hi
    apply (derived_quasi g i).mpr
    exact mapped_quasi P.complex hf b (max P.upper K.upper) (m - 1)
      (fun j hj => P.outside j (.inr (by omega))) (fun j hj => K.outside j (.inr (by omega)))
      (fun j => projective_flat hα _ (hp j)) K.flat (fun j hj => (derived_quasi b j).mp (ha j hj))
      i (by omega)

/-- A bounded relative perfect complex on a flat chart admits a bounded-above projective
resolution whose quasi-isomorphism survives base change followed by flat refinement. -/
public theorem resolved_extension {β : A' ⟶ C} {f : B ⟶ C} (hα : RingHom.Flat α.hom)
    (hf : FlatRefinement α β f) (K : RelativePerfectComplex α) :
    ∃ (F : CochainComplex (ModuleCat.{u} B) ℤ) (p : F ⟶ K.complex),
      (∃ n : ℤ, ∀ i, n < i → IsZero (F.X i)) ∧ (∀ i, Projective (F.X i)) ∧ QuasiIso p ∧
      QuasiIso (((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).map p) := by
  have ht (i : ℤ) (hi : K.upper < i) := K.outside i (.inr hi)
  obtain ⟨F, p, hF, hp, hq⟩ := projective_resolution K.complex K.upper ht
  refine ⟨F, p, ⟨K.upper, hF⟩, hp, hq, ⟨?_⟩⟩
  intro i
  exact mapped_quasi F hf p K.upper (i - 1) hF ht (fun j => projective_flat hα _ (hp j))
    K.flat (fun _ _ => inferInstance) i (by omega)

end MathlibExt.AlgebraicGeometry.SpaceFamily

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticResidueModule

import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Sections of the analytic pullback of a module

Every section of the analytic pullback of an algebraic module is locally a combination of pullbacks
of algebraic sections with holomorphic coefficients. If the analytic pullback is left exact, the
sections of the kernel of the pullback of a morphism are locally such combinations of algebraic
sections of the kernel of the morphism.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticPullbackSections

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d] [RegularFunctions X d]

/-- The pullback of an algebraic section. -/
def can {F : X.left.Modules} {V : X.left.Opens} (f : F.val.obj (op V)) :
    ((pullback X d).obj F).val.obj (op (analyticOpen X V)) :=
  ((pullbackPushforwardAdjunction X d).unit.app F).val.app (op V) f

theorem can_def {F : X.left.Modules} {V : X.left.Opens} (f : F.val.obj (op V)) :
    can (d := d) f = ((pullbackPushforwardAdjunction X d).unit.app F).val.app (op V) f := by
  exact rfl

/-- A morphism from the analytic pullback is determined on pullbacks of algebraic sections by the
adjoint morphism. -/
theorem homEquiv_symm_app_can {F : X.left.Modules} {M : AnalyticModules X d}
    (φ : F ⟶ (pushforward X d).obj M) {V : X.left.Opens} (f : F.val.obj (op V)) :
    (((pullbackPushforwardAdjunction X d).homEquiv F M).symm φ).val.app (op (analyticOpen X V))
      (can (d := d) f) = φ.val.app (op V) f := by
  have h₁ : (pullbackPushforwardAdjunction X d).unit.app F ≫
      (pushforward X d).map (((pullbackPushforwardAdjunction X d).homEquiv F M).symm φ) = φ :=
    (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  exact congr($(h₁).val.app (op V) f)

/-- Two morphisms from the analytic pullback are equal if they agree on pullbacks of algebraic
sections. -/
theorem hom_ext_can {F : X.left.Modules} {M : AnalyticModules X d}
    {φ ψ : (pullback X d).obj F ⟶ M} (h : ∀ (V : X.left.Opens) (f : F.val.obj (op V)),
      φ.val.app (op (analyticOpen X V)) (can (d := d) f) =
        ψ.val.app (op (analyticOpen X V)) (can (d := d) f)) : φ = ψ := by
  refine ((pullbackPushforwardAdjunction X d).homEquiv _ _).injective ?_
  refine (Adjunction.homEquiv_unit _ _ _ _).trans
    (Eq.trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm)
  ext V f
  exact h V f

theorem can_add {F : X.left.Modules} {V : X.left.Opens} (f g : F.val.obj (op V)) :
    can (d := d) (f + g) = can f + can g :=
  map_add (((pullbackPushforwardAdjunction X d).unit.app F).val.app (op V)).hom f g

theorem can_zero {F : X.left.Modules} {V : X.left.Opens} :
    can (d := d) (0 : F.val.obj (op V)) = 0 :=
  map_zero (((pullbackPushforwardAdjunction X d).unit.app F).val.app (op V)).hom

theorem can_smul {F : X.left.Modules} {V : X.left.Opens} (r : Γ(X.left, V))
    (f : F.val.obj (op V)) :
    can (d := d) ((show X.left.ringCatSheaf.obj.obj (op V) from r) • f) =
      AnalyticLocalParameters.regular X d r • can f := by
  rw [AnalyticLocalParameters.regular_def]
  exact (((pullbackPushforwardAdjunction X d).unit.app F).val.app (op V)).hom.map_smul
    (show X.left.ringCatSheaf.obj.obj (op V) from r) f

theorem can_res {F : X.left.Modules} {V V' : X.left.Opens} (h : V' ≤ V) (f : F.val.obj (op V)) :
    can (d := d) (F.val.map (homOfLE h).op f) =
      res _ (show analyticOpen X V' ≤ analyticOpen X V from fun _ hp ↦ h hp) (can f) :=
  PresheafOfModules.naturality_apply ((pullbackPushforwardAdjunction X d).unit.app F).val _ f

theorem can_map {F F' : X.left.Modules} (φ : F ⟶ F') {V : X.left.Opens} (f : F.val.obj (op V)) :
    can (d := d) (φ.val.app (op V) f) = ((pullback X d).map φ).val.app _ (can f) :=
  congr($((pullbackPushforwardAdjunction X d).unit.naturality φ).val.app (op V) f)

omit [RegularFunctions X d] in
theorem res_smul' {M : AnalyticModules X d} {U V : Opens (space X)} (h : V ≤ U)
    (a : (holomorphicRingSheaf X d).obj.obj (op U)) (s : M.val.obj (op U)) :
    res M h (a • s) = (holomorphicRingSheaf X d).obj.map (homOfLE h).op a • res M h s :=
  M.val.map_smul (homOfLE h).op a s

/-- The combinations with holomorphic coefficients on `N` of pullbacks of algebraic sections over an
algebraic open set `V`. -/
def algSpan (F : X.left.Modules) {N : Opens (space X)} {V : X.left.Opens}
    (h : N ≤ analyticOpen X V) :
    Submodule ((holomorphicRingSheaf X d).obj.obj (op N)) (((pullback X d).obj F).val.obj (op N)) :=
  Submodule.span _ (Set.range fun f : F.val.obj (op V) ↦ res _ h (can (d := d) f))

theorem algSpan_def (F : X.left.Modules) {N : Opens (space X)} {V : X.left.Opens}
    (h : N ≤ analyticOpen X V) : algSpan (d := d) F h =
      Submodule.span _ (Set.range fun f : F.val.obj (op V) ↦ res _ h (can (d := d) f)) := by
  exact rfl

theorem res_can_mem_algSpan {F : X.left.Modules} {N : Opens (space X)} {V : X.left.Opens}
    (h : N ≤ analyticOpen X V) (f : F.val.obj (op V)) :
    res _ h (can (d := d) f) ∈ algSpan F h :=
  Submodule.subset_span ⟨f, rfl⟩

theorem res_mem_algSpan {F : X.left.Modules} {N N' : Opens (space X)} {V V' : X.left.Opens}
    (h : N ≤ analyticOpen X V) (h' : N' ≤ analyticOpen X V') (hN : N' ≤ N) (hV : V' ≤ V)
    {s : ((pullback X d).obj F).val.obj (op N)} (hs : s ∈ algSpan (d := d) F h) :
    res _ hN s ∈ algSpan (d := d) F h' := by
  refine Submodule.span_induction (p := fun s _ ↦ res _ hN s ∈ algSpan (d := d) F h') ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨f, rfl⟩
    have h₁ : res _ hN (res _ h (can (d := d) f)) =
        res _ h' (can (d := d) (F.val.map (homOfLE hV).op f)) := by
      rw [can_res, res_res, res_res]
    rw [h₁]
    exact res_can_mem_algSpan h' _
  · rw [res_zero]
    exact Submodule.zero_mem _
  · intro s t _ _ hs ht
    rw [res_add]
    exact Submodule.add_mem _ hs ht
  · intro a s _ hs
    rw [res_smul']
    exact Submodule.smul_mem _ _ hs

/-- The sections that are locally combinations of pullbacks of algebraic sections. -/
private def IsLocalComb {F : X.left.Modules} {U : Opens (space X)}
    (s : ((pullback X d).obj F).val.obj (op U)) : Prop :=
  ∀ p ∈ U, ∃ (N : Opens (space X)) (_ : p ∈ N) (hN : N ≤ U) (V : X.left.Opens)
    (h : N ≤ analyticOpen X V), res _ hN s ∈ algSpan (d := d) F h

/-- The module of the sections that are locally combinations of pullbacks of algebraic sections. -/
private def localComb (F : X.left.Modules) : ((pullback X d).obj F).Submodule where
  obj U :=
    { carrier := {s | IsLocalComb (U := U.unop) s}
      add_mem' := fun {s t} hs ht p hp ↦ by
        obtain ⟨N, hpN, hN, V, h, hs⟩ := hs p hp
        obtain ⟨N', hpN', hN', V', h', ht⟩ := ht p hp
        refine ⟨N ⊓ N', ⟨hpN, hpN'⟩, inf_le_left.trans hN, V ⊓ V', fun q hq ↦ ⟨h hq.1, h' hq.2⟩, ?_⟩
        rw [res_add]
        refine Submodule.add_mem _ ?_ ?_
        · have h₁ := res_mem_algSpan (h' := fun q (hq : q ∈ N ⊓ N') ↦
            (show q ∈ analyticOpen X (V ⊓ V') from ⟨h hq.1, h' hq.2⟩)) h inf_le_left inf_le_left hs
          rwa [res_res] at h₁
        · have h₁ := res_mem_algSpan (h' := fun q (hq : q ∈ N ⊓ N') ↦
            (show q ∈ analyticOpen X (V ⊓ V') from ⟨h hq.1, h' hq.2⟩)) h' inf_le_right inf_le_right
            ht
          rwa [res_res] at h₁
      zero_mem' := fun p hp ↦ ⟨U.unop, hp, le_rfl, ⊤, fun _ _ ↦ trivial, by
        rw [res_zero]
        exact Submodule.zero_mem _⟩
      smul_mem' := fun a s hs p hp ↦ by
        obtain ⟨N, hpN, hN, V, h, hs⟩ := hs p hp
        refine ⟨N, hpN, hN, V, h, ?_⟩
        rw [res_smul']
        exact Submodule.smul_mem _ _ hs }
  map {U U'} i s hs p hp := by
    obtain ⟨N, hpN, hN, V, h, hs⟩ := hs p (i.unop.le hp)
    refine ⟨N ⊓ U'.unop, ⟨hpN, hp⟩, inf_le_right, V, fun q hq ↦ h hq.1, ?_⟩
    have h₁ := res_mem_algSpan (h' := fun q (hq : q ∈ N ⊓ U'.unop) ↦ h hq.1) h inf_le_left le_rfl hs
    rw [res_res] at h₁
    have h₂ := res_res ((pullback X d).obj F) (inf_le_right : N ⊓ U'.unop ≤ U'.unop) i.unop.le s
    exact h₂ ▸ h₁
  isSheaf U s hs p hp := by
    obtain ⟨U', i, hi, hpU'⟩ := hs p hp
    obtain ⟨N, hpN, hN, V, h, hs⟩ := hi p hpU'
    refine ⟨N, hpN, hN.trans i.le, V, h, ?_⟩
    have h₂ := res_res ((pullback X d).obj F) hN i.le s
    exact h₂ ▸ hs

private theorem isLocalComb_can {F : X.left.Modules} {V : X.left.Opens} (f : F.val.obj (op V)) :
    IsLocalComb (can (d := d) f) := fun _ hp ↦
  ⟨analyticOpen X V, hp, le_rfl, V, le_rfl, res_can_mem_algSpan _ _⟩

/-- The map from an algebraic module to the pushforward of the local combinations. -/
private def canComb (F : X.left.Modules) :
    F ⟶ (pushforward X d).obj (localComb (d := d) F).toSheafOfModules where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun f := (⟨can f, isLocalComb_can f⟩ :
            (localComb (d := d) F).obj (op (analyticOpen X V.unop)))
          map_zero' := Subtype.ext can_zero
          map_add' f g := Subtype.ext (can_add f g) }
      naturality V V' i := by
        ext f
        exact Subtype.ext (can_res i.unop.le f) }
    fun V r f ↦ Subtype.ext
      ((((pullbackPushforwardAdjunction X d).unit.app F).val.app V).hom.map_smul r f)

/-- Every section of the analytic pullback of an algebraic module is locally a combination of
pullbacks of algebraic sections. -/
theorem exists_mem_algSpan {F : X.left.Modules} {U : Opens (space X)}
    (s : ((pullback X d).obj F).val.obj (op U)) {p : space X} (hp : p ∈ U) :
    ∃ (N : Opens (space X)) (_ : p ∈ N) (hN : N ≤ U) (V : X.left.Opens)
      (h : N ≤ analyticOpen X V), res _ hN s ∈ algSpan (d := d) F h := by
  let G := (localComb (d := d) F).toSheafOfModules
  let ψ : (pullback X d).obj F ⟶ G :=
    ((pullbackPushforwardAdjunction X d).homEquiv F G).symm (canComb F)
  have h₁ : ψ ≫ (localComb (d := d) F).ι = 𝟙 _ := by
    refine ((pullbackPushforwardAdjunction X d).homEquiv _ _).injective ?_
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
    rfl
  have h₂ : (localComb (d := d) F).ι.val.app (op U) (ψ.val.app (op U) s) = s :=
    congr($(h₁).val.app (op U) s)
  have h₃ : IsLocalComb ((localComb (d := d) F).ι.val.app (op U) (ψ.val.app (op U) s)) :=
    (show (localComb (d := d) F).obj (op U) from ψ.val.app (op U) s).2
  rw [h₂] at h₃
  exact h₃ p hp

/-- If the analytic pullback is left exact, a section of the pullback of the source of a morphism of
algebraic modules that maps to zero is locally a combination of pullbacks of algebraic sections of
the source that map to zero. -/
theorem exists_mem_span_ker [PreservesFiniteLimits (pullback X d)] {F F' : X.left.Modules}
    (φ : F ⟶ F') {U : Opens (space X)} (s : ((pullback X d).obj F).val.obj (op U))
    (hs : ((pullback X d).map φ).val.app (op U) s = 0) {p : space X} (hp : p ∈ U) :
    ∃ (N : Opens (space X)) (_ : p ∈ N) (hN : N ≤ U) (V : X.left.Opens)
      (h : N ≤ analyticOpen X V), res _ hN s ∈
        Submodule.span ((holomorphicRingSheaf X d).obj.obj (op N)) (Set.range
          fun f : {f : F.val.obj (op V) // φ.val.app (op V) f = 0} ↦
            res _ h (can (d := d) f.1)) := by
  -- The section comes from the pullback of the kernel.
  let S : ShortComplex X.left.Modules := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel φ)
  have hS' : (S.map (pullback X d)).Exact :=
    hS.map_of_mono_of_preservesKernel (pullback X d) inferInstance inferInstance
  have hmono : Mono (S.map (pullback X d)).f :=
    inferInstanceAs (Mono ((pullback X d).map (kernel.ι φ)))
  obtain ⟨t, rfl⟩ := exists_eq_of_exact _ hS' hmono U s hs
  obtain ⟨N, hpN, hN, V, h, ht⟩ := exists_mem_algSpan t hp
  refine ⟨N, hpN, hN, V, h, ?_⟩
  change res _ hN (((pullback X d).map (kernel.ι φ)).val.app (op U) t) ∈ _
  rw [← app_res]
  refine Submodule.span_induction (p := fun s _ ↦
    ((pullback X d).map (kernel.ι φ)).val.app (op N) s ∈
      Submodule.span ((holomorphicRingSheaf X d).obj.obj (op N)) (Set.range
        fun f : {f : F.val.obj (op V) // φ.val.app (op V) f = 0} ↦
          res _ h (can (d := d) f.1))) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨f, rfl⟩
    have h₁ : ((pullback X d).map (kernel.ι φ)).val.app (op N) (res _ h (can (d := d) f)) =
        res _ h (can (d := d) ((kernel.ι φ).val.app (op V) f)) := by
      rw [app_res, can_map]
    rw [h₁]
    exact Submodule.subset_span
      ⟨⟨(kernel.ι φ).val.app (op V) f, congr($(kernel.condition φ).val.app (op V) f)⟩, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro s t _ _ hs ht
    rw [map_add]
    exact Submodule.add_mem _ hs ht
  · intro a s _ hs
    have h₁ : ((pullback X d).map (kernel.ι φ)).val.app (op N) (a • s) =
        a • ((pullback X d).map (kernel.ι φ)).val.app (op N) s :=
      (((pullback X d).map (kernel.ι φ)).val.app (op N)).hom.map_smul a s
    rw [h₁]
    exact Submodule.smul_mem _ _ hs

end MathlibExt.AlgebraicGeometry.AnalyticPullbackSections

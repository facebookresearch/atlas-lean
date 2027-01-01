/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.FlagPresheaf
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# A local criterion for the comparison maps

Evaluation of presheaves of modules and sheafification are exact. Thus we
can work with cycles and boundaries on a basis, and then sheafify the
induced maps on homology.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open CategoryTheory CategoryTheory.Limits Opposite PrimeFieldDeRham
open _root_.AlgebraicGeometry

section

open ShortComplex

variable {R : Type} [Ring R] {A B : ShortComplex (ModuleCat.{0} R)}

private theorem class_zero (x : A.cycles) :
    A.homologyπ x = 0 ↔ ∃ y : A.X₁, A.f y = A.iCycles x := by
  let C := ShortComplex.mk A.toCycles A.homologyπ A.toCycles_comp_homologyπ
  have e := (moduleCat_exact_iff C).mp (exact_of_g_is_cokernel C A.homologyIsCokernel)
  constructor
  · intro h
    obtain ⟨y, hy⟩ := e x h
    change A.toCycles y = x at hy
    exact ⟨y, by rw [← hy]; exact congr($(A.toCycles_i.symm) y)⟩
  · rintro ⟨y, hy⟩
    have eq : A.toCycles y = x :=
      (ModuleCat.mono_iff_injective A.iCycles).mp inferInstance
        (congr($(A.toCycles_i) y).trans hy)
    rw [← eq]
    exact congr($(A.toCycles_comp_homologyπ) y)

private theorem compare_modules (φ : A ⟶ B)
    (inj : ∀ x : A.X₂, A.g x = 0 → ∀ y : B.X₁, B.f y = φ.τ₂ x → ∃ z, A.f z = x)
    (surj : ∀ y : B.X₂, B.g y = 0 → ∃ x : A.X₂, A.g x = 0 ∧ ∃ z, B.f z = y - φ.τ₂ x) :
    ShortComplex.QuasiIso φ := by
  have natural (x : A.cycles) :
      homologyMap φ (A.homologyπ x) = B.homologyπ (cyclesMap φ x) :=
    congr($(homologyπ_naturality φ) x)
  have compat (x : A.cycles) : B.iCycles (cyclesMap φ x) = φ.τ₂ (A.iCycles x) :=
    congr($(cyclesMap_i φ) x)
  rw [ShortComplex.quasiIso_iff]
  have mono : Mono (homologyMap φ) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective A.homologyπ).mp inferInstance x
    rw [natural, class_zero] at hx
    obtain ⟨y, hy⟩ := hx
    rw [compat] at hy
    exact (class_zero x).mpr (inj _ congr($(A.iCycles_g) x) y hy)
  have epi : Epi (homologyMap φ) := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective B.homologyπ).mp inferInstance y
    obtain ⟨x, hx, z, hz⟩ := surj (B.iCycles y) congr($(B.iCycles_g) y)
    let c : A.cycles := A.cyclesMk x hx
    have hc : A.iCycles c = x := A.i_cyclesMk x hx
    refine ⟨A.homologyπ c, ?_⟩
    rw [natural, eq_comm, ← sub_eq_zero, ← map_sub, class_zero]
    exact ⟨z, by rw [map_sub, compat, hc, hz]⟩
  exact isIso_of_mono_of_epi _

end

variable {p : ℕ} {X : PrimeFieldScheme p}

theorem sheafify_iso {A B : PresheafOfModulesOfCommRing X.left.presheaf} (f : A ⟶ B)
    {b : Set X.left.Opens} (hb : TopologicalSpace.Opens.IsBasis b)
    (h : ∀ U ∈ b, IsIso (f.app (op U))) :
    IsIso ((PresheafOfModules.sheafification.{0} (𝟙 X.left.ringCatSheaf.obj)).map f) := by
  let F := PresheafOfModules.sheafification.{0} (𝟙 X.left.ringCatSheaf.obj)
  let J := Opens.grothendieckTopology X.left
  let g := (PresheafOfModules.toPresheaf _).map f
  have hi : Presheaf.IsLocallyInjective J g := by
    constructor
    intro U a a' ha x hx
    obtain ⟨V, hv, hxv, i⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp hb hx
    refine ⟨V, homOfLE i, ?_, hxv⟩
    have := h V hv
    let j := (homOfLE i).op
    exact (ModuleCat.mono_iff_injective (f.app (op V))).mp inferInstance
      ((NatTrans.naturality_apply g j a).trans
        ((congrArg (B.presheaf.map j) ha).trans (NatTrans.naturality_apply g j a').symm))
  have hs : Presheaf.IsLocallySurjective J g := by
    constructor
    intro U a x hx
    obtain ⟨V, hv, hxv, i⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp hb hx
    refine ⟨V, homOfLE i, ?_, hxv⟩
    have := h V hv
    exact (ModuleCat.epi_iff_surjective (f.app (op V))).mp inferInstance
      (B.presheaf.map (homOfLE i).op a)
  have h' := (J.W_iff g).mp (J.W_of_isLocallyBijective g)
  let e := PresheafOfModules.sheafificationCompToSheaf.{0} (𝟙 X.left.ringCatSheaf.obj)
  suffices IsIso ((SheafOfModules.toSheaf _).map (F.map f)) from
    isIso_of_reflects_iso _ (SheafOfModules.toSheaf _)
  change IsIso ((F ⋙ SheafOfModules.toSheaf _).map f)
  rw [← NatIso.naturality_2 e f, isIso_comp_left_iff, isIso_comp_right_iff]
  exact h'

private theorem mapped_iff {C : Type*} [Category* C] [Abelian C]
    {D : Type*} [Category* D] [Abelian D] {A B : ShortComplex C}
    (f : A ⟶ B) (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology] :
    ShortComplex.QuasiIso (F.mapShortComplex.map f) ↔
      IsIso (F.map (ShortComplex.homologyMap f)) := by
  rw [ShortComplex.quasiIso_iff, ← isIso_comp_left_iff (A.mapHomologyIso F).hom,
    ← ShortComplex.mapHomologyIso_hom_naturality, isIso_comp_right_iff]

abbrev onSheaves (X : PrimeFieldScheme p) :=
  (PresheafOfModules.sheafification.{0} (𝟙 X.left.ringCatSheaf.obj)).mapHomologicalComplex
    (ComplexShape.up ℕ)

theorem compare_at
    {K L : CochainComplex (PresheafOfModulesOfCommRing X.left.presheaf) ℕ} (f : K ⟶ L)
    {b : Set X.left.Opens} (hb : TopologicalSpace.Opens.IsBasis b)
    (i j k : ℕ) (hi : (ComplexShape.up ℕ).prev j = i) (hk : (ComplexShape.up ℕ).next j = k)
    (inj : ∀ U ∈ b, ∀ x : (K.X j).obj (op U), (K.d j k).app (op U) x = 0 →
      ∀ y : (L.X i).obj (op U), (L.d i j).app (op U) y = (f.f j).app (op U) x →
        ∃ z, (K.d i j).app (op U) z = x)
    (surj : ∀ U ∈ b, ∀ y : (L.X j).obj (op U), (L.d j k).app (op U) y = 0 →
      ∃ x : (K.X j).obj (op U), (K.d j k).app (op U) x = 0 ∧
        ∃ z, (L.d i j).app (op U) z = y - (f.f j).app (op U) x) :
    QuasiIsoAt ((onSheaves X).map f) j := by
  rw [quasiIsoAt_iff' _ i j k hi hk]
  let φ := (HomologicalComplex.shortComplexFunctor' _ _ i j k).map f
  let F := PresheafOfModules.sheafification.{0} (𝟙 X.left.ringCatSheaf.obj)
  change ShortComplex.QuasiIso (F.mapShortComplex.map φ)
  rw [mapped_iff]
  apply sheafify_iso _ hb
  intro U hU
  let E := PresheafOfModules.evaluation.{0} X.left.ringCatSheaf.obj (op U)
  change IsIso (E.map (ShortComplex.homologyMap φ))
  rw [← mapped_iff]
  exact compare_modules _ (inj U hU) (surj U hU)

end MathlibExt.AlgebraicGeometry.DeligneIllusie

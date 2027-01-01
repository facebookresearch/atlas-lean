/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Extension
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundlePullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

@[expose] public noncomputable section

/-!
# Frames trivialize sheaves of modules

If `r` sections of a sheaf of modules over an open set `U` restrict to bases of the sections over
every open subset of `U`, then the sheaf is trivial of rank `r` over `U`.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

attribute [local instance] Abelian.hasFiniteBiproducts

-- The map from the structure sheaf given by a family of sections multiplies by the sections.
private theorem unitHomEquiv_symm_app {Y : Scheme.{u}} (M : SheafOfModules.{u} Y.ringCatSheaf)
    (s : M.sections) (O : Y.Opens) (a : Y.ringCatSheaf.obj.obj (op O)) :
    (M.unitHomEquiv.symm s).val.app (op O) a = a • (show M.val.obj (op O) from s.val (op O)) := by
  have h1 := M.unitHomEquiv_apply_coe (M.unitHomEquiv.symm s) (op O)
  rw [Equiv.apply_symm_apply] at h1
  have h2 : (M.unitHomEquiv.symm s).val.app (op O) a = (M.unitHomEquiv.symm s).val.app (op O)
      (a • (show (SheafOfModules.unit Y.ringCatSheaf).val.obj (op O) from
        (1 : Y.ringCatSheaf.obj.obj (op O)))) := by
    congr 1
    exact (mul_one a).symm
  rw [h2, map_smul]
  exact congrArg (a • ·) h1.symm

-- Evaluate a finite sum of sheaf morphisms on a section term by term.
theorem sum_app {Y : Scheme.{u}} {M N : Y.Modules} {ι : Type*} (S : Finset ι) (φ : ι → (M ⟶ N))
    (O : Y.Opens) (m : Γ(M, O)) :
    (∑ i ∈ S, φ i).app O m = ∑ i ∈ S, (φ i).app O m := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private theorem image_le_of_ι {X : Scheme.{u}} (U : X.Opens) (O : (U : Scheme.{u}).Opens) :
    U.ι ''ᵁ O ≤ U := by
  have := U.ι.image_le_opensRange O
  rwa [Scheme.Opens.opensRange_ι] at this

-- A section over `U` as a family of sections of the restriction of `F` to `U`.
private def frameSection {X : Scheme.{u}} (F : X.Modules) (U : X.Opens) (s : Γ(F, U)) :
    ((Scheme.Modules.restrictFunctor U.ι).obj F).sections :=
  ⟨fun O ↦ F.presheaf.map (homOfLE (image_le_of_ι U O.unop)).op s, fun {O O'} i ↦ by
    change F.presheaf.map _ (F.presheaf.map _ s) = F.presheaf.map _ s
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl⟩

-- **Frames trivialize.** If sections `e` of `F` over `U` restrict to bases of the sections over
-- every open subset of `U`, then `F` is trivial of rank `r` over `U`.
theorem nonempty_pullback_iso_trivialBundle_of_frame {X : Scheme.{u}} (F : X.Modules)
    (U : X.Opens) {r : ℕ} (e : Fin r → Γ(F, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U), ∃ b : Module.Basis (Fin r) Γ(X, W) Γ(F, W),
      ∀ i, b i = F.presheaf.map (homOfLE hW).op (e i)) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj F ≅ trivialBundle U r) := by
  classical
  let M := (Scheme.Modules.restrictFunctor U.ι).obj F
  let B : Fin r → (U : Scheme.{u}).Modules :=
    fun _ ↦ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf
  let φ : ∀ i, B i ⟶ M := fun i ↦ M.unitHomEquiv.symm (frameSection F U (e i))
  let Φ : (⨁ B) ⟶ M := biproduct.desc φ
  have hdecomp : ∀ (O : (U : Scheme.{u}).Opens) (x : Γ(⨁ B, O)),
      x = ∑ i, (biproduct.ι B i).app O ((biproduct.π B i).app O x) := by
    intro O x
    have h := congrArg (fun χ : (⨁ B) ⟶ (⨁ B) ↦ χ.app O x) (biproduct.total (f := B))
    simp only at h
    rw [sum_app] at h
    exact h.symm
  have hπι : ∀ (O : (U : Scheme.{u}).Opens) (i j : Fin r) (c : Γ(B j, O)),
      (biproduct.π B i).app O ((biproduct.ι B j).app O c) = if j = i then c else 0 := by
    intro O i j c
    rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    by_cases hij : j = i
    · subst hij
      rw [biproduct.ι_π_self, ite_eq_left rfl]
      rfl
    · rw [biproduct.ι_π_ne _ hij, ite_eq_right hij]
      rfl
  have hbij : ∀ O : (U : Scheme.{u}).Opens, Function.Bijective (Φ.app O) := by
    intro O
    let W := U.ι ''ᵁ O
    obtain ⟨b, hb⟩ := he W (image_le_of_ι U O)
    let ψ := U.ι.appIso O
    let toR : Γ(SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf, O) → Γ((U : Scheme.{u}), O) :=
      fun c ↦ c
    let ofR : Γ((U : Scheme.{u}), O) → Γ(SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf, O) :=
      fun c ↦ c
    let toFW : Γ(M, O) → Γ(F, W) := fun m ↦ m
    have hinjF : Function.Injective toFW := fun _ _ h ↦ h
    have keyO : ∀ x : Γ(⨁ B, O),
        toFW (Φ.app O x) = ∑ i, ψ.inv (toR ((biproduct.π B i).app O x)) • b i := by
      intro x
      conv_lhs => rw [hdecomp O x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, biproduct.ι_desc]
      refine (unitHomEquiv_symm_app M _ _ _).trans ?_
      rw [hb i]
      rfl
    constructor
    · intro x y hxy
      have h1 := (keyO x).symm.trans ((congrArg toFW hxy).trans (keyO y))
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
      simp only [← sub_smul] at h1
      have h2 : ∀ i, (biproduct.π B i).app O x = (biproduct.π B i).app O y := by
        intro i
        have h3 := Fintype.linearIndependent_iff.mp b.linearIndependent _ h1 i
        rw [sub_eq_zero] at h3
        exact (ConcreteCategory.bijective_of_isIso ψ.inv).1 h3
      rw [hdecomp O x, hdecomp O y]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (h2 i)
    · intro m
      let c : ∀ i, Γ(B i, O) := fun i ↦ ofR (ψ.hom (b.repr (toFW m) i))
      refine ⟨∑ i, (biproduct.ι B i).app O (c i), hinjF ?_⟩
      rw [keyO]
      conv_rhs => rw [← b.sum_repr (toFW m)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, Finset.sum_eq_single j (fun i _ hij ↦ by rw [hπι,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij]) (by simp),
        hπι, ite_eq_left rfl]
      congr 1
      exact ψ.hom_inv_id_apply _
  have : IsIso Φ := ModulesCohomology.isIso_of_app_bijective Φ hbij
  exact ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app F ≪≫ (asIso Φ).symm ≪≫
    biproduct.isoCoproduct B⟩

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

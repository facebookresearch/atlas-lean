/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGScalarExtensionModels

/-!
# Enriched restriction of right DG modules

Precomposition with the opposite DG functor restricts a homogeneous natural transformation
by evaluating its components at the image objects. The differential, identity and composition
of such transformations are computed objectwise.

Sources: B. Keller, *Deriving DG categories*, §§1.2, 6.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels

universe u

/-- Enrich the literal precomposition restriction with its fixed components. -/
def enriched_dg_module_restriction (k : Type u) [CommRing k]
    (C D : DGCat k) (f : C ⟶ D) : RestrictionModel f := by
  let res {M N : RightModule k D} (n : ℤ) :
      DGHom k n M N →ₗ[k] DGHom k n (restrictModule f M) (restrictModule f N) :=
    let pull := LinearMap.pi fun x : Cᵒᵖ ↦
      DGFunctor.dgApp (F := M) (G := N) k n (op (f.obj x.unop))
    (DGFunctor.dgHomEquiv k (restrictModule f M) (restrictModule f N) n).symm.toLinearMap ∘ₗ
      pull.codRestrict (DGFunctor.natTransSubmodule (restrictModule f M) (restrictModule f N) n) (by
        intro a
        rw [DGFunctor.mem_natTransSubmodule, DGFunctor.isNatural_def]
        intro x y p m b h₁ h₂
        let F := EnrichedFunctor.op (V := Cochains k) f
        have ha := DGFunctor.dgComp_dgMap_dgApp k a (F.dgMap p b) h₁ h₂
        rw [← EnrichedFunctor.comp_dgMap F M.toEnrichedFunctor b,
          ← EnrichedFunctor.comp_dgMap F N.toEnrichedFunctor b] at ha
        exact ha)
  have app {M N : RightModule k D} {n : ℤ} (a : DGHom k n M N) (x : Cᵒᵖ) :
      DGFunctor.dgApp k n x (res n a) = DGFunctor.dgApp k n (op (f.obj x.unop)) a :=
    DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x
  have hd {M N : RightModule k D} (n : ℤ) (a : DGHom k n M N) :
      res (n + 1) (dgDifferential k n a) = dgDifferential k n (res n a) := by
    apply DGFunctor.dgHom_ext k
    intro x
    rw [app, DGFunctor.dgApp_dgDifferential, DGFunctor.dgApp_dgDifferential, app]
    rfl
  have hi (M : RightModule k D) : res 0 (dgId k M) = dgId k (restrictModule f M) := by
    apply DGFunctor.dgHom_ext k
    intro x
    rw [app, DGFunctor.dgApp_dgId, DGFunctor.dgApp_dgId]
    rfl
  have hc {M N P : RightModule k D} {p q r : ℤ} (a : DGHom k p M N) (b : DGHom k q N P)
      (h : p + q = r) : res r (dgComp k a b h) = dgComp k (res p a) (res q b) h := by
    apply DGFunctor.dgHom_ext k
    intro x
    rw [app, DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp, app, app]
    rfl
  refine ⟨EnrichedFunctor.ofDGMap (restrictModule f) (fun n ↦ res n) hd hi hc, fun _ ↦ rfl, ?_⟩
  intro M N n a x
  apply heq_of_eq
  exact (congrArg (DGFunctor.dgApp k n x)
    (EnrichedFunctor.dgMap_ofDGMap (restrictModule f) (fun i ↦ res i) hd hi hc n a)).trans
      (app a x)

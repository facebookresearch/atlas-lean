/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowMaps
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Structural bounds make both maps of the finite-window cospan invertible

Native truncation triangles and their native cohomology sequences prove
the lower-map criterion a+d≤n and the upper-map criterion n≤b+e. The
input K can be unbounded in both directions. No interchange of functors
and truncations, window isomorphism, or convergence is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe uC vC wC uD vD wD

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

private theorem first_map_isIso (Δ : Triangle (DerivedCategory D)) (hΔ : Δ ∈ distTriang _)
    (n : ℤ) (h₀ : IsZero ((homologyFunctor D n).obj Δ.obj₃))
    (hPrev : IsZero ((homologyFunctor D (n - 1)).obj Δ.obj₃)) :
    IsIso ((homologyFunctor D n).map Δ.mor₁) := by
  letI : Epi ((homologyFunctor D n).map Δ.mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff Δ hΔ n).mpr (h₀.eq_of_tgt _ _)
  letI : Mono ((homologyFunctor D n).map Δ.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff Δ hΔ (n - 1) n (by omega)).mpr
      (hPrev.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

private theorem second_map_isIso (Δ : Triangle (DerivedCategory D)) (hΔ : Δ ∈ distTriang _)
    (n : ℤ) (h₀ : IsZero ((homologyFunctor D n).obj Δ.obj₁))
    (hNext : IsZero ((homologyFunctor D (n + 1)).obj Δ.obj₁)) :
    IsIso ((homologyFunctor D n).map Δ.mor₂) := by
  letI : Mono ((homologyFunctor D n).map Δ.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff Δ hΔ n).mpr (h₀.eq_of_src _ _)
  letI : Epi ((homologyFunctor D n).map Δ.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff Δ hΔ n (n + 1) rfl).mpr
      (hNext.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable (T : DerivedCategory C ⥤ DerivedCategory D) [T.CommShift ℤ] [T.IsTriangulated]
  (e d : ℤ) [hAmplitude : StructuralAmplitude T e d] (n a b : ℤ) (K : DerivedCategory C)

include hAmplitude in
/-- The discarded lower tail has image below degree n when a+d≤n. -/
theorem lowerMap_isIso (ha : a + d ≤ n) : IsIso (lowerMap T n a K) := by
  let A := (TStructure.t.truncLT a).obj K
  letI : A.IsLE (a - 1) := by dsimp [A]; infer_instance
  haveI := StructuralAmplitude.isLE_obj (T := T) (e := e) (d := d) A (a - 1)
  let Δ := T.mapTriangle.obj ((TStructure.t.triangleLTGE a).obj K)
  have hΔ : Δ ∈ distTriang _ :=
    T.map_distinguished _ (TStructure.t.triangleLTGE_distinguished a K)
  exact second_map_isIso Δ hΔ n
    (DerivedCategory.isZero_of_isLE (T.obj A) (a - 1 + d) n (by omega))
    (DerivedCategory.isZero_of_isLE (T.obj A) (a - 1 + d) (n + 1) (by omega))

include hAmplitude in
/-- The discarded upper tail has image above degree n when n≤b+e. -/
theorem upperMap_isIso (hb : n ≤ b + e) : IsIso (upperMap T n a b K) := by
  let L := (TStructure.t.truncGE a).obj K
  let B := (TStructure.t.truncGT b).obj L
  letI : B.IsGE (b + 1) := by dsimp [B]; infer_instance
  haveI := StructuralAmplitude.isGE_obj (T := T) (e := e) (d := d) B (b + 1)
  let Δ := T.mapTriangle.obj ((TStructure.t.triangleLEGT b).obj L)
  have hΔ : Δ ∈ distTriang _ :=
    T.map_distinguished _ (TStructure.t.triangleLEGT_distinguished b L)
  exact first_map_isIso Δ hΔ n
    (DerivedCategory.isZero_of_isGE (T.obj B) (b + 1 + e) n (by omega))
    (DerivedCategory.isZero_of_isGE (T.obj B) (b + 1 + e) (n - 1) (by omega))

end DerivedCategory.FiniteWindow

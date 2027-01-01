/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Linear.GeneralizedEigenKernel
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Functor comparison of native eigen-kernels

An additive functor has the native kernel comparison for each endomorphism power. For an
additive `R`-linear functor, the comparison is natural for the actual transport maps, and
the functor preserves the affine intertwining equation and the scalar shift. The
comparison is an isomorphism when the functor preserves the corresponding kernel.
-/

@[expose] public section
noncomputable section

universe u v u' v' u'' v'' w

namespace CategoryTheory.Linear

open CategoryTheory.Limits

variable {R : Type w} [Semiring R]
  {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear R C] [HasKernels C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear R D] [HasKernels D]
  {E : Type u''} [Category.{v''} E] [Preadditive E] [CategoryTheory.Linear R E] [HasKernels E]

omit [HasKernels C] [HasKernels D] in
/-- The functor's native endomorphism monoid map preserves every power. -/
theorem mapEnd_pow_asHom (F : C ⥤ D) {X : C} (T : End X) (n : ℕ) :
    F.map (T ^ n).asHom = ((F.mapEnd X T) ^ n).asHom := by
  exact congrArg End.asHom (map_pow (F.mapEnd X) T n)

omit [HasKernels C] [HasKernels D] in
/-- A linear additive functor preserves an actual scaled intertwining relation. -/
theorem map_scaled_intertwining (F : C ⥤ D) [F.Additive] [Functor.Linear R F]
    {X Y : C} (φ : X ⟶ Y) (TX : End X) (TY : End Y) (c : R)
    (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) :
    F.map φ ≫ (F.mapEnd Y TY).asHom =
      c • ((F.mapEnd X TX).asHom ≫ F.map φ) := by
  simpa only [Functor.mapEnd_apply_asHom, Functor.map_comp, Functor.map_smul] using F.congr_map h

omit [HasKernels C] [HasKernels D] in
/-- The same functor preserves the complete affine equation, including its translation. -/
theorem AffineIntertwines.map (F : C ⥤ D) [F.Additive] [Functor.Linear R F]
    {X Y : C} {φ : X ⟶ Y} {TX : End X} {TY : End Y} {c d : R}
    (h : AffineIntertwines φ TX TY c d) :
    AffineIntertwines (F.map φ) (F.mapEnd X TX) (F.mapEnd Y TY) c d := by
  unfold AffineIntertwines at h ⊢
  simpa only [Functor.mapEnd_apply_asHom, Functor.map_comp, Functor.map_add,
    Functor.map_smul] using F.congr_map h

omit [HasKernels C] [HasKernels D] in
/-- The actual scalar shift is preserved by the native endomorphism map. -/
theorem mapEnd_shift (F : C ⥤ D) [F.Additive] [Functor.Linear R F]
    {X : C} (T : End X) (r : R) :
    F.mapEnd X (T - r • 1) = F.mapEnd X T - r • 1 := by
  apply End.ext
  change F.map (T.asHom - r • 𝟙 X) = F.map T.asHom - r • 𝟙 (F.obj X)
  simp

/-- Kernel comparison, followed by the equality supplied by the native endomorphism map. -/
def powerKernelComparison (F : C ⥤ D) [F.Additive] {X : C} (T : End X) (n : ℕ) :
    F.obj (kernel (T ^ n).asHom) ⟶ kernel ((F.mapEnd X T) ^ n).asHom :=
  kernelComparison (T ^ n).asHom F ≫ (kernelIsoOfEq (mapEnd_pow_asHom F T n)).hom

/-- The comparison is characterized by the image of the native kernel inclusion. -/
@[reassoc (attr := simp)]
theorem powerKernelComparison_ι (F : C ⥤ D) [F.Additive] {X : C} (T : End X) (n : ℕ) :
    powerKernelComparison F T n ≫ kernel.ι ((F.mapEnd X T) ^ n).asHom =
      F.map (kernel.ι (T ^ n).asHom) := by
  simp only [powerKernelComparison, Category.assoc, kernelIsoOfEq_hom_comp_ι,
    kernelComparison_comp_ι]

/-- Native kernel comparison is natural for every actual scaled transport map. -/
theorem powerKernelComparison_naturality (F : C ⥤ D) [F.Additive] [Functor.Linear R F]
    {X Y : C} (φ : X ⟶ Y) (TX : End X) (TY : End Y) (c : R)
    (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) (n : ℕ) :
    F.map (powerKernelMap φ TX TY c h n) ≫ powerKernelComparison F TY n =
      powerKernelComparison F TX n ≫ powerKernelMap (F.map φ)
        (F.mapEnd X TX) (F.mapEnd Y TY) c (map_scaled_intertwining F φ TX TY c h) n := by
  apply (cancel_mono (kernel.ι ((F.mapEnd Y TY) ^ n).asHom)).1
  simp only [Category.assoc, powerKernelComparison_ι, powerKernelMap_ι,
    powerKernelComparison_ι_assoc, ← F.map_comp]

/-- The identity functor's power-kernel comparison is the identity. -/
@[simp]
theorem powerKernelComparison_id {X : C} (T : End X) (n : ℕ) :
    powerKernelComparison (𝟭 C) T n = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (T ^ n).asHom)).1
  rw [Category.id_comp]
  change powerKernelComparison (𝟭 C) T n ≫
      kernel.ι (((𝟭 C).mapEnd X T) ^ n).asHom = (𝟭 C).map (kernel.ι (T ^ n).asHom)
  exact powerKernelComparison_ι (𝟭 C) T n

/-- Comparison for a composite functor is the composite of its actual comparisons. -/
theorem powerKernelComparison_comp (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] {X : C} (T : End X) (n : ℕ) :
    G.map (powerKernelComparison F T n) ≫ powerKernelComparison G (F.mapEnd X T) n =
      powerKernelComparison (F ⋙ G) T n := by
  apply (cancel_mono (kernel.ι (((F ⋙ G).mapEnd X T) ^ n).asHom)).1
  calc
    (G.map (powerKernelComparison F T n) ≫ powerKernelComparison G (F.mapEnd X T) n) ≫
        kernel.ι (((F ⋙ G).mapEnd X T) ^ n).asHom =
        G.map (powerKernelComparison F T n) ≫
          G.map (kernel.ι ((F.mapEnd X T) ^ n).asHom) := by
      change (G.map (powerKernelComparison F T n) ≫ powerKernelComparison G (F.mapEnd X T) n) ≫
          kernel.ι ((G.mapEnd (F.obj X) (F.mapEnd X T)) ^ n).asHom = _
      rw [Category.assoc, powerKernelComparison_ι]
    _ = G.map (powerKernelComparison F T n ≫ kernel.ι ((F.mapEnd X T) ^ n).asHom) :=
      (G.map_comp _ _).symm
    _ = G.map (F.map (kernel.ι (T ^ n).asHom)) := by rw [powerKernelComparison_ι]
    _ = powerKernelComparison (F ⋙ G) T n ≫
        kernel.ι (((F ⋙ G).mapEnd X T) ^ n).asHom :=
      (powerKernelComparison_ι (F ⋙ G) T n).symm

/-- Preservation of this particular native kernel earns an isomorphism comparison. -/
instance powerKernelComparison_isIso (F : C ⥤ D) [F.Additive] {X : C} (T : End X) (n : ℕ)
    [PreservesLimit (parallelPair (T ^ n).asHom 0) F] :
    IsIso (powerKernelComparison F T n) := by
  dsimp only [powerKernelComparison]
  infer_instance

/-- The eigen-kernel comparison retains the same scalar and shifted mapped operator. -/
def generalizedEigenKernelComparison (F : C ⥤ D) [F.Additive] [Functor.Linear R F]
    {X : C} (T : End X) (r : R) (n : ℕ) :
    F.obj (generalizedEigenKernel T r n) ⟶ generalizedEigenKernel (F.mapEnd X T) r n := by
  exact powerKernelComparison F (T - r • 1) n ≫
    (kernelIsoOfEq (congrArg (fun U : End (F.obj X) => (U ^ n).asHom)
      (mapEnd_shift F T r))).hom

/-- The affine eigen-kernel comparison is natural for the actual affine transport maps. -/
theorem generalizedEigenKernelComparison_naturality (F : C ⥤ D)
    [F.Additive] [Functor.Linear R F] {X Y : C} {φ : X ⟶ Y}
    {TX : End X} {TY : End Y} {c d : R}
    (h : AffineIntertwines φ TX TY c d) (r : R) (n : ℕ) :
    F.map (h.kernelMap r n) ≫ generalizedEigenKernelComparison F TY (c * r + d) n =
      generalizedEigenKernelComparison F TX r n ≫ (h.map F).kernelMap r n := by
  have hι (Z : C) (TZ : End Z) (s : R) :
      generalizedEigenKernelComparison F TZ s n ≫
          kernel.ι ((F.mapEnd Z TZ - s • 1) ^ n).asHom =
        F.map (kernel.ι ((TZ - s • 1) ^ n).asHom) := by
    simp only [generalizedEigenKernelComparison, Category.assoc,
      kernelIsoOfEq_hom_comp_ι, powerKernelComparison_ι]
  apply (cancel_mono (kernel.ι ((F.mapEnd Y TY - (c * r + d) • 1) ^ n).asHom)).1
  calc
    (F.map (h.kernelMap r n) ≫ generalizedEigenKernelComparison F TY (c * r + d) n) ≫
        kernel.ι ((F.mapEnd Y TY - (c * r + d) • 1) ^ n).asHom =
        F.map (h.kernelMap r n) ≫ F.map (kernel.ι ((TY - (c * r + d) • 1) ^ n).asHom) := by
      rw [Category.assoc, hι]
    _ = F.map (h.kernelMap r n ≫ kernel.ι ((TY - (c * r + d) • 1) ^ n).asHom) :=
      (F.map_comp _ _).symm
    _ = F.map (kernel.ι ((TX - r • 1) ^ n).asHom ≫ φ) := by
      rw [AffineIntertwines.kernelMap_ι]
    _ = F.map (kernel.ι ((TX - r • 1) ^ n).asHom) ≫ F.map φ := F.map_comp _ _
    _ = (generalizedEigenKernelComparison F TX r n ≫
        kernel.ι ((F.mapEnd X TX - r • 1) ^ n).asHom) ≫ F.map φ := by rw [hι]
    _ = generalizedEigenKernelComparison F TX r n ≫
        (kernel.ι ((F.mapEnd X TX - r • 1) ^ n).asHom ≫ F.map φ) := Category.assoc _ _ _
    _ = generalizedEigenKernelComparison F TX r n ≫
        ((h.map F).kernelMap r n ≫ kernel.ι ((F.mapEnd Y TY - (c * r + d) • 1) ^ n).asHom) := by
      rw [AffineIntertwines.kernelMap_ι]
    _ = (generalizedEigenKernelComparison F TX r n ≫ (h.map F).kernelMap r n) ≫
        kernel.ι ((F.mapEnd Y TY - (c * r + d) • 1) ^ n).asHom := (Category.assoc _ _ _).symm

end CategoryTheory.Linear

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilParameterPlane

@[expose] public noncomputable section

/-!
# Base change of a pencil family
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies

universe u
variable {k : Type u} [Field k]

section Functors
variable {X Y Z : Scheme.{u}} {M N : X.Modules} {P Q : Y.Modules}

-- A pair of comparison maps on the modules induces a square on the five coefficients.
theorem five_natural (F : Five M N) {A B : X.Modules ⥤ Y.Modules} (h : A ≅ B)
    (G : Five (A.obj M) (A.obj N)) (H : Five (B.obj M) (B.obj N))
    (hG : G = ⟨A.map F.fst, A.map F.snd, A.map F.shift, A.map F.diag, A.map F.mixed⟩)
    (hH : H = ⟨B.map F.fst, B.map F.snd, B.map F.shift, B.map F.diag, B.map F.mixed⟩) :
    Five.Square G H (h.app M).hom (h.app N).hom := by
  subst G H
  exact ⟨h.hom.naturality _, h.hom.naturality _, h.hom.naturality _, h.hom.naturality _,
    h.hom.naturality _⟩

-- Comparison of kernels under a base change and an isomorphism of the ambient diagrams.
def kernelComparison [IsIntegral Y] (g : Y ⟶ X) (p : M ⟶ N) [Epi p]
    (q : P ⟶ Q) (e : (Scheme.Modules.pullback g).obj M ≅ P)
    (d : (Scheme.Modules.pullback g).obj N ≅ Q)
    (h : (Scheme.Modules.pullback g).map p ≫ d.hom = e.hom ≫ q)
    {r : ℕ} (hp : IsVectorBundle (kernel p) r) (hq : IsVectorBundle (kernel q) r) :
    (Scheme.Modules.pullback g).obj (kernel p) ≅ kernel q := by
  let α := kernel.mapIso ((Scheme.Modules.pullback g).map p) q e d h
  have := epi_pullbackKernelMap g p
  have := isIso_of_epi_of_isVectorBundle
    (vb_pullback g hp) (vb_of_iso hq α.symm) (pullbackKernelMap g p)
  exact asIso (pullbackKernelMap g p) ≪≫ α

-- Inclusion formula for the kernel comparison.
theorem kernelComparison_ι [IsIntegral Y] (g : Y ⟶ X) (p : M ⟶ N) [Epi p]
    (q : P ⟶ Q) (e : (Scheme.Modules.pullback g).obj M ≅ P)
    (d : (Scheme.Modules.pullback g).obj N ≅ Q)
    (h : (Scheme.Modules.pullback g).map p ≫ d.hom = e.hom ≫ q)
    {r : ℕ} (hp : IsVectorBundle (kernel p) r) (hq : IsVectorBundle (kernel q) r) :
    (kernelComparison g p q e d h hp hq).hom ≫ kernel.ι q =
      (Scheme.Modules.pullback g).map (kernel.ι p) ≫ e.hom := by
  have h1 : (kernel.mapIso ((Scheme.Modules.pullback g).map p) q e d h).hom ≫ kernel.ι q =
      kernel.ι _ ≫ e.hom := by exact kernel.lift_ι _ _ _
  have h2 : pullbackKernelMap g p ≫ kernel.ι _ = (Scheme.Modules.pullback g).map (kernel.ι p) :=
    kernel.lift_ι _ _ _
  change (pullbackKernelMap g p ≫ (kernel.mapIso _ q e d h).hom) ≫ kernel.ι q = _
  rw [Category.assoc, h1, ← Category.assoc, h2]

end Functors

variable {C B B' : Over (Spec (.of k))} {M N : C.left.Modules}

-- Pullback along a map of bases respecting the projection to the curve.
def overComparison (g : (prod C B').left ⟶ (prod C B).left)
    (he : g ≫ (prod.fst : prod C B ⟶ C).left = (prod.fst : prod C B' ⟶ C).left) :=
  Scheme.Modules.pullbackComp g (prod.fst : prod C B ⟶ C).left ≪≫ Scheme.Modules.pullbackCongr he

-- Pulling constants back along a map preserving the first projection.
private theorem comp_constantSec (g : (prod C B').left ⟶ (prod C B).left)
    (he : g ≫ (prod.fst : prod C B ⟶ C).left = (prod.fst : prod C B' ⟶ C).left) (c : k) :
    g.appTop (constantSec C B c) = constantSec C B' c := by
  have h := congrArg Scheme.Hom.appTop he
  rw [Scheme.Hom.comp_appTop] at h
  exact ConcreteCategory.congr_hom h (globalScalarMap C.hom c)

-- Pulling the base functions back along a map of bases.
theorem comp_onProduct (C : Over (Spec (.of k))) (g : B' ⟶ B) (a : Γ(B.left, ⊤)) :
    (prod.map (𝟙 C) g).left.appTop (onProduct C B a) = onProduct C B' (g.left.appTop a) := by
  have h := congrArg Scheme.Hom.appTop (congrArg Over.Hom.left (prod.map_snd (𝟙 C) g))
  simp only [Over.comp_left, Scheme.Hom.comp_appTop] at h
  exact ConcreteCategory.congr_hom h a

-- The square of pencil morphisms under arbitrary change of parameter scheme.
theorem family_square (F : Five M N) (D : Params B) (n : ℕ) (ζ : k) (g : B' ⟶ B)
    (h : (prod.map (𝟙 C) g).left ≫ (prod.fst : prod C B ⟶ C).left =
      (prod.fst : prod C B' ⟶ C).left) :
    let e := overComparison (prod.map (𝟙 C) g).left h
    (Scheme.Modules.pullback (prod.map (𝟙 C) g).left).map (familyMap (C := C) F D n ζ) ≫
      (pullCopies _ (e.app N) (Fin n)).hom = (pullCopies _ (e.app M) (Fin n ⊕ Fin n)).hom ≫
        familyMap (C := C) F (D.comp g) n ζ := by
  intro e
  let a := (prod.map (𝟙 C) g).left
  let b := (prod.fst : prod C B ⟶ C).left
  let c := (prod.fst : prod C B' ⟶ C).left
  have hh := five_natural F e ((F.pull b).pull a) (F.pull c) rfl rfl
  have H := Five.pull_pencil a (F.pull c) (e.app M) (e.app N) hh n
    (constantSec C B ζ) (onProduct C B D.u) (onProduct C B D.z)
  rw [comp_constantSec _ h, comp_onProduct, comp_onProduct] at H
  exact H

-- Restriction to parameters over which the pencil is locally surjective gives an epimorphism.
theorem epi_family_of_open (F : Five M N) (D : Params B) (n : ℕ) (ζ : k) (g : B' ⟶ B)
    (h : ∀ y, (prod.map (𝟙 C) g).left y ∈ epiOpen (familyMap (C := C) F D n ζ)) :
    Epi (familyMap (C := C) F (D.comp g) n ζ) := by
  have hq : (prod.map (𝟙 C) g).left ≫ (prod.fst : prod C B ⟶ C).left =
      (prod.fst : prod C B' ⟶ C).left := by rw [← Over.comp_left, prod.map_fst, Category.comp_id]
  have := epi_of_mapsTo_epiOpen _ _ h
  exact epi_of_epi_fac (family_square (C := C) F D n ζ g hq).symm

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

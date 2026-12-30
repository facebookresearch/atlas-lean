/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilParameterOpen

@[expose] public noncomputable section

/-!
# The stable family over the invariant affine open
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies
open MathlibExt.AlgebraicGeometry.StableBundleModuli

universe u
variable {k : Type u} [Field k] {C B : Over (Spec (.of k))} {n r : ℕ} {ζ : k}

-- Pullback comparison along a rational point section.
private def pointComparison (C : Over (Spec (.of k))) (x : 𝟙_ (Over (Spec (.of k))) ⟶ B) :=
  Scheme.Modules.pullbackComp (pointSection C B x).left (prod.fst : prod C B ⟶ C).left ≪≫
    Scheme.Modules.pullbackCongr (show (pointSection C B x).left ≫
      (prod.fst : prod C B ⟶ C).left = 𝟙 _ by
        rw [← Over.comp_left, pointSection, prod.lift_fst]
        rfl) ≪≫
    Scheme.Modules.pullbackId C.left

private theorem point_constant (C : Over (Spec (.of k))) (x : 𝟙_ (Over (Spec (.of k))) ⟶ B)
    (c : k) : (pointSection C B x).left.appTop (constantSec C B c) = globalScalarMap C.hom c := by
  have h := congrArg Scheme.Hom.appTop (congrArg Over.Hom.left
    (show pointSection C B x ≫ prod.fst = 𝟙 C from prod.lift_fst _ _))
  rw [Over.comp_left, Over.id_left, Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
  exact (ConcreteCategory.congr_hom h (globalScalarMap C.hom c)).trans rfl

private theorem point_parameter (C : Over (Spec (.of k))) (x : 𝟙_ (Over (Spec (.of k))) ⟶ B)
    (a : Γ(B.left, ⊤)) :
    (pointSection C B x).left.appTop (onProduct C B a) = globalScalarMap C.hom (evalSec x a) := by
  have h := congrArg Scheme.Hom.appTop (congrArg Over.Hom.left
    (show pointSection C B x ≫ prod.snd = toUnit C ≫ x from prod.lift_snd _ _))
  simp only [Over.comp_left, Scheme.Hom.comp_appTop] at h
  refine (ConcreteCategory.congr_hom h a).trans ?_
  change C.hom.appTop (x.left.appTop a) = C.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv
    ((Scheme.ΓSpecIso (.of k)).hom (x.left.appTop a)))
  rw [Iso.hom_inv_id_apply]

variable {M N : C.left.Modules}

-- The pencil evaluated at a rational point of the base.
private abbrev pointMap (C : Over (Spec (.of k))) {M N : C.left.Modules}
    (F : Five M N) (D : Params B)
    (n : ℕ) (ζ : k) (x : 𝟙_ (Over (Spec (.of k))) ⟶ B) :=
  F.pencil n (globalScalarMap C.hom ζ) (globalScalarMap C.hom (evalSec x D.u))
    (globalScalarMap C.hom (evalSec x D.z))

-- Base change of the pencil to a rational point.
private theorem point_square (F : Five M N) (D : Params B) (n : ℕ) (ζ : k)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ B) :
    let e := pointComparison C x
    (Scheme.Modules.pullback (pointSection C B x).left).map (familyMap (C := C) F D n ζ) ≫
      (pullCopies _ (e.app N) (Fin n)).hom = (pullCopies _ (e.app M) (Fin n ⊕ Fin n)).hom ≫
        pointMap C F D n ζ x := by
  intro e
  let g := (pointSection C B x).left
  let p := (prod.fst : prod C B ⟶ C).left
  have hh := five_natural F e ((F.pull p).pull g) F rfl rfl
  have H := Five.pull_pencil g F (e.app M) (e.app N) hh n
    (constantSec C B ζ) (onProduct C B D.u) (onProduct C B D.z)
  rw [point_constant, point_parameter, point_parameter] at H
  exact H

-- Epimorphisms of pencil families give epimorphisms at each point.
private theorem point_epi (F : Five M N) (D : Params B) (n : ℕ) (ζ : k)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ B) [Epi (familyMap (C := C) F D n ζ)] :
    Epi (pointMap C F D n ζ x) := epi_of_epi_fac (point_square F D n ζ x).symm

-- Rank of the kernel of a family of surjective pencils.
private theorem family_rank [IsIntegral (prod C B).left] [IsLocallyNoetherian (prod C B).left]
    (F : Five M N) (hM : IsVectorBundle M r) (hN : IsVectorBundle N r) (D : Params B) (n : ℕ)
    (ζ : k) [Epi (familyMap (C := C) F D n ζ)] :
    IsVectorBundle (kernel (familyMap (C := C) F D n ζ)) (n * r) := by
  let p := (prod.fst : prod C B ⟶ C).left
  exact kernel_bundle_of_add _ (bundle_copies (vb_pullback p hM) (Fin n ⊕ Fin n))
    (bundle_copies (vb_pullback p hN) (Fin n)) (by simp [add_mul])

variable [IsAlgClosed k] [IsProperCurve C.hom] [SmoothOfRelativeDimension 1 C.hom]
  [IsIntegral C.left]
  [Algebra k C.left.functionField] {hf : algebraMap k C.left.functionField = kK C.hom}
  {T : PointCharts C.left} {d : ℤ} (P : T.Presentation C.hom hf r d)

-- Let `r, n > 0` and let `B` be a scheme of finite type over `k` with `C × B` integral and locally
-- noetherian. If the pencil family over `B` is an epimorphism in the twists `q` and `q - m`, and
-- the section inequality `Strong` holds at the parameters of every rational point of `B`, then the
-- kernel in the twist `q - m` is a stable family of rank `n r` and degree `n d`.
theorem stable_family (hr : 0 < r) (hn : 0 < n)
    [IsIntegral (prod C B).left] [IsLocallyNoetherian (prod C B).left]
    [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] (D : Params B) (ζ : k)
    [Epi (familyMap (C := C) (P.five P.q) D n ζ)]
    [Epi (familyMap (C := C) (P.five (P.q - (P.m : ℤ))) D n ζ)]
    (h : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ B, P.Strong n ζ (evalSec x D.u) (evalSec x D.z)) :
    IsStableFamily C B (n * r) (Nat.mul_pos hn hr) (n * d)
      (kernel (familyMap (C := C) (P.five (P.q - (P.m : ℤ))) D n ζ)) := by
  let j := P.q - (P.m : ℤ)
  let F := P.five j
  have hk := family_rank (C := C) F (P.transition.twist_bundle j)
    (P.transition.twist_bundle (j + P.q)) D n ζ
  refine ⟨inferInstance, inferInstance, hk, fun x ↦ ?_⟩
  have h₁ : Epi (P.fibreMapAt P.q n ζ (evalSec x D.u) (evalSec x D.z)) :=
    point_epi (C := C) (P.five P.q) D n ζ x
  have h₂ : Epi (P.fibreMapAt j n ζ (evalSec x D.u) (evalSec x D.z)) :=
    point_epi (C := C) F D n ζ x
  obtain ⟨hs, hd⟩ := P.stable_fibre hr hn (h x)
  let e := pointComparison C x
  have hq := P.fibre_rank j n ζ (evalSec x D.u) (evalSec x D.z)
  let α := kernelComparison (pointSection C B x).left (familyMap (C := C) F D n ζ)
    (pointMap C F D n ζ x) (pullCopies _ (e.app _) (Fin n ⊕ Fin n)) (pullCopies _ (e.app _) (Fin n))
    (point_square (C := C) F D n ζ x) hk hq
  exact ⟨vb_pullback _ hk, isStable_of_iso C.hom α _ hq _ hs,
    (bundleDegree_eq_of_iso C.hom α _ hq).trans hd⟩

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

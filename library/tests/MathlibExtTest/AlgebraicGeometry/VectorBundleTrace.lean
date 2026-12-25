/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.VectorBundleTrace
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.LinearAlgebra.Basis.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Module
open MathlibExt.AlgebraicGeometry.BundleTrace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open WantedExt.AlgebraicGeometry.BundleTraceWanted

universe u

-- On the affine line bundle O over Spec Z, a local endomorphism is traced by evaluating at 1.
private abbrev ZSpec := Spec (CommRingCat.of ℤ)

example (a : Γ(endSheaf ZSpec (structureModule ZSpec), ⊤)) :
    ((bundle_trace ZSpec _ 1 ((isVectorBundle_one_iff _).2
      (isLineBundle_structureModule ZSpec))).trace.val.app (op ⊤)).hom a =
      localEndomorphism ZSpec (structureModule ZSpec) ⊤ a (1 : Γ(ZSpec, ⊤)) := by
  let T := bundle_trace ZSpec _ 1 ((isVectorBundle_one_iff _).2 (isLineBundle_structureModule ZSpec))
  let b := Basis.singleton (Fin 1) Γ(ZSpec, ⊤)
  let f : Module.End Γ(ZSpec, ⊤) Γ(ZSpec, ⊤) := localEndomorphism ZSpec (structureModule ZSpec) ⊤ a
  calc
    _ = (LinearMap.toMatrix b b f).trace := T.frame_trace ⊤ (isAffineOpen_top _) b a
    _ = f 1 := by simp [Matrix.trace, LinearMap.toMatrix_apply, b]

-- A two-dimensional affine frame detects precisely the diagonal entries, not the off-diagonal ones.
example {X : Scheme.{u}} (E : X.Modules) (hE : IsVectorBundle E 2) (U : X.Opens)
    (hU : IsAffineOpen U) (b : Basis (Fin 2) Γ(X, U) Γ(E, U)) (a : Γ(endSheaf X E, U)) :
    ((bundle_trace X E 2 hE).trace.val.app (op U)).hom a =
      b.repr (localEndomorphism X E U a (b 0)) 0 +
        b.repr (localEndomorphism X E U a (b 1)) 1 := by
  let f : Module.End Γ(X, U) Γ(E, U) := localEndomorphism X E U a
  calc
    _ = (LinearMap.toMatrix b b f).trace := (bundle_trace X E 2 hE).frame_trace U hU b a
    _ = b.repr (f (b 0)) 0 + b.repr (f (b 1)) 1 := by
      simp [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply]

private lemma free_bundle (X : Scheme.{u}) (r : ℕ) : IsVectorBundle (trivialBundle X r) r := by
  intro x
  let U : X.Opens := ⊤
  refine ⟨U, trivial, ⟨PreservesCoproduct.iso (Scheme.Modules.pullback U.ι)
    (fun _ : Fin r => structureModule X) ≪≫ Sigma.mapIso (fun _ => ?_)⟩⟩
  exact ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm ≪≫
    Scheme.Modules.restrictUnitIso U.ι

-- The scalar 3 on the actual free rank-two bundle over Spec Z has trace 6.
example : let E := trivialBundle ZSpec 2
    let T := bundle_trace ZSpec E 2 (free_bundle _ _)
    (show Γ(ZSpec, ⊤) from T.trace.val.app (op ⊤)
      ((scalarEndomorphisms ZSpec E).val.app (op ⊤) (3 : Γ(ZSpec, ⊤)))) = 6 := by
  let E := trivialBundle ZSpec 2
  let T := bundle_trace ZSpec E 2 (free_bundle _ _)
  have h := congrArg (fun f : structureModule ZSpec ⟶ structureModule ZSpec =>
    (f.val.app (op ⊤)).hom (3 : Γ(ZSpec, ⊤))) T.scalar_trace
  rw [two_nsmul] at h
  exact h.trans (show (3 : Γ(ZSpec, ⊤)) + 3 = 6 by norm_num)

-- The localization statement also applies to the empty basis in rank zero.
example (f : Γ(ZSpec, ⊤)) :
    IsLocalizedModule.Away f
      ((trivialBundle ZSpec 0).val.map (homOfLE (ZSpec.basicOpen_le f)).op).hom :=
  basic_restriction (free_bundle _ 0) (isAffineOpen_top _) f

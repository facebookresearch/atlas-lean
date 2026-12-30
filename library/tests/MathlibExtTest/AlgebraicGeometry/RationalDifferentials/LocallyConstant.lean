/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.RationalDifferentials.LocallyConstant
import Mathlib.Tactic

/-!
# Locally constant families of rational differentials

Constant families of differentials are locally constant modulo regular differentials, and so are the
combinations of locally constant families with constant coefficients.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace KaehlerDifferential
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open CurveAdeles

universe u

namespace MathlibExtTest.AlgebraicGeometry.RationalDifferentials.LocallyConstant

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)}
  {hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c)}

private theorem isLocallyConstantModRegular_const (v : Ω[X.functionField⁄k]) :
    IsLocallyConstantModRegular hf fun _ ↦ v :=
  fun _ ↦ ⟨⊤, trivial, fun _ _ ↦ by rw [sub_self]; exact zero_mem _⟩

private theorem isLocallyConstantModRegular_smul_add (c : k) {p q : X → Ω[X.functionField⁄k]}
    (hp : IsLocallyConstantModRegular hf p) (hq : IsLocallyConstantModRegular hf q) :
    IsLocallyConstantModRegular hf fun x ↦ c • p x + q x := fun x ↦ by
  obtain ⟨W, hx, hW⟩ := hp x
  obtain ⟨W', hx', hW'⟩ := hq x
  refine ⟨W ⊓ W', ⟨hx, hx'⟩, fun y hy ↦ ?_⟩
  rw [add_sub_add_comm, ← smul_sub]
  exact add_mem ((regularForms (localRings hf y)).smul_of_tower_mem c (hW y hy.1)) (hW' y hy.2)

end MathlibExtTest.AlgebraicGeometry.RationalDifferentials.LocallyConstant

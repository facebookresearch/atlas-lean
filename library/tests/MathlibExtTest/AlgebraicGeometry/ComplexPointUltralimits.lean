/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.ComplexPointUltralimits

open AlgebraicGeometry CategoryTheory Filter
open MathlibExt.AlgebraicGeometry.ComplexAnalytification ComplexPoints

variable {X : Scheme.{0}} {y : X ⟶ Spec (.of ℂ)} {U : X.Opens}

-- Constants evaluate to constant germs even if the chart is only eventual.
example {ι : Type} {u : Ultrafilter ι} (p : ι → ComplexPoints y)
    (hp : ∀ᶠ i in (u : Filter ι), (p i).Mem U) (c : ℂ) :
    germEval p hp (constHom (y := y) U c) = (↑(fun _ : ι ↦ c) : Germ (u : Filter ι) ℂ) := by
  refine Germ.coe_eq.mpr (hp.mono fun i hi ↦ ?_)
  exact (evalOrZero_of_mem _ _ hi).trans (eval_constHom c _ hi)

-- Over the original field affine reconstruction recovers the section itself.
example (x : ComplexPoints y) (hx : x.Mem U) (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (evalHom x hx)) ≫ hU.fromSpec = x.hom :=
  specMap_evaluation hU x.hom hx.ge

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFEtaleFunctions

open AlgebraicGeometry CategoryTheory

universe u

-- Testing on one surjective étale chart detects equality.
example {X Y : Scheme.{u}} (p : Y ⟶ X) [Etale p] (hp : Function.Surjective p)
    (s t : Γ(X, ⊤)) (e : p.appTop s = p.appTop t) : s = t :=
  Scheme.eq_of_etale_local fun x => ⟨Y, p, inferInstance, hp x, e⟩

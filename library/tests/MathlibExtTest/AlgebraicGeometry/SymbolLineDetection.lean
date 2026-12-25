/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolLineDetection

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

-- Test the case of arbitrary source and trivial target.
example {X : Scheme.{0}} [IsIntegral X] {A : X.Modules} (a b : A ⟶ structureModule X)
    (h : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ X),
      (Scheme.Modules.pullback f).map a = (Scheme.Modules.pullback f).map b) : a = b :=
  (isLineBundle_structureModule X).hom_ext_field h

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolSectionDetection

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open GenericSectionMaps CoherentCurveLinearSeries

-- Compare arbitrary top sections using only the native pullback formula.
example {Y : Scheme.{0}} [IsIntegral Y] (s t : Γ(structureModule Y, ⊤))
    (h : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ Y),
      localPullbackSection f (structureModule Y) ⊤ ⊤ (by simp) s =
        localPullbackSection f (structureModule Y) ⊤ ⊤ (by simp) t) : s = t :=
  localPullbackSection_ext_field (isLineBundle_structureModule Y) h

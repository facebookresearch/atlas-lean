/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolAdaptedBases

open CategoryTheory MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants

-- Obtain compatible bases of both complexes from acyclicity of the first.
example {K : Type} [Field K] {C D : Complex K} (e : C.cochain ≅ D.cochain)
    (h : ∀ i, Function.Surjective (boundaryMap K C i)) :
    ∃ (B : AdaptedBases K C) (B' : AdaptedBases K D), B'.asFree = B.asFree.transport e := by
  obtain ⟨B⟩ := adaptedBases_nonempty h
  exact ⟨B, B.transport e, B.transport_asFree e⟩

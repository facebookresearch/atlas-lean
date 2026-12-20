/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SinglePoleSeparatesDedekindOverrings

open MetaMathlibExt IsDedekindDomain

example (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {S T : Set (HeightOneSpectrum R)} (h : S ≠ T) :
    S.integer K ≠ T.integer K := fun e ↦ h ((single_pole_separates_dedekind_overrings R K).2 e)

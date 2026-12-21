/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PlasticCubicSixUnits

open MetaMathlibExt
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (t : 𝓞 K) (ht : t^3=t+1)
    (σ : K →+* ℝ) (h : 0 < σ (t:K)) : IsUnit t := by
  obtain ⟨u,hu,_⟩ := plastic_cubic_six_units t ht σ h
  exact ⟨u,hu⟩

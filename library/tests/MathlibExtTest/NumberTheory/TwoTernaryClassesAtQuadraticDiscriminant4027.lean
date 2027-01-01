/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoTernaryClassesAtQuadraticDiscriminant4027

import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient

open MetaMathlibExt NumberField Module

example : (13, -9, 79) ∈ reducedFormsOfDiscriminant (-4027) := by
  rw [GaussClassNumberTotient.mem_reducedForms]
  unfold BinaryQuadraticForm.IsGaussReduced; decide

example {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2) (w : 𝓞 K)
    (hw : w ^ 2 = w - 1007) : Nonempty (Multiplicative (ZMod 3 × ZMod 3) ≃* ClassGroup (𝓞 K)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,e,_⟩ :=
    the_primes_above_thirteen_and_seventeen_generate_the_minus_4027_quadratic_class_group hk w hw
  exact ⟨e⟩

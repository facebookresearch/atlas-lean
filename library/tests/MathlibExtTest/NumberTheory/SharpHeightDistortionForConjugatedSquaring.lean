/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpHeightDistortionForConjugatedSquaring

import Mathlib

open MetaMathlibExt

example : ∃ f : Fin 4 → ℕ, ∀ i, f i = ![184, 740, 2980, 11918] i :=
  ⟨_, sharp_height_distortion_for_conjugated_squaring.2.2.2⟩

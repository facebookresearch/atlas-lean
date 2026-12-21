/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ComposedFeatureSpectralTail
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n m : ℕ} (mask : BoolCube n) (f : Fin m → BoolCube n → Bool)
    (g : (Fin m → Bool) → Bool) (S : Finset (Fin n)) (neg : cubeChi n S mask = -1)
    (fixed : ∀ j x, f j (cubeMul x mask) = f j x) :
    boolFourierCoeff n (fun x => cubeVal (g (fun i => f i x))) S = 0 := by
  have h := composed_feature_spectral_tail (fun _ : Unit => mask) f g {S} 0
    (fun T ht => by obtain rfl := mem_singleton.mp ht; simp [neg])
  simp [fixed] at h; exact h

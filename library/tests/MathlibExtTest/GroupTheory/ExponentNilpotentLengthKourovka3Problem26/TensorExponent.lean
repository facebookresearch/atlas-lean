/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ExponentNilpotentLengthKourovka3Problem26.TensorExponent

/-!
# A translation in homogeneous coordinates
-/

open MathlibExt.GroupTheory.AffineTensor

local notation "K" => ZMod 3
local notation "V" => (Fin 3 → Fin 2) → K

example (v : V) : (LinearMap.id + (LinearMap.snd K V K).smulRight (v, (0 : K)) :
    Module.End K (V × K)) ^ 72 = 1 := by
  refine pow_eq_one _ (fun u => ?_) (fun _ => 1) (fun _ => isUnit_one) 1 (fun x => ?_) <;> simp

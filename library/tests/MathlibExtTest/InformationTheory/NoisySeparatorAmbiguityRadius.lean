/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NoisySeparatorAmbiguityRadius
import Mathlib.Tactic

open InformationTheory Set

-- The closed ceiling obstruction is active: the first possible rival exists at error two.
example : let fit := fun (w : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) =>
      0≤t ∧ w i-t=1 ∧ ∀ j,j≠i → 1<(w j-t)*(w i-t)
    ∃ w : Fin 3 → ℝ,(∀ j,|w j-(![3,5,7] : Fin 3 → ℝ) j|≤2) ∧
      ∃ i : Fin 3,i≠0 ∧ ∃ t≤2,fit w i t := by
  intro fit
  have h := noisy_separator_ambiguity_radius (fun _ => 1) ![3,5,7] (fun _ => by norm_num)
    2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [fit,one_mul,mul_one,one_pow] using h.mpr (by norm_num)

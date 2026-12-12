/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FreeBaselineDecayProbePlacement
import Mathlib.Tactic

open InformationTheory Real Set

-- With rate one and horizon two a midpoint probe is strictly suboptimal,
-- not merely another maximizer, whatever the positive amplitude.
example (a : ℝ) (ap : 0<a) : let E := fun t : ℝ => exp (-t)
    let J := fun x : ℝ => (E x-1)*(-a*2*E 2)-(E 2-1)*(-a*x*E x)
    |J 1| < |J (1-2/(exp 2-1))| := by
  intro E J
  have z := free_baseline_decay_probe_placement 1 2 a (by norm_num) (by norm_num) ap
  have less := z.1.2
  have h := z.2.2 1 (by constructor <;> norm_num)
  apply lt_of_le_of_ne
  · simpa [E,J] using h.1
  · intro eq; have u := h.2.mp (by simpa [E,J] using eq)
    rw [←u] at less; norm_num at less

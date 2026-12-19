/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.BandBarrier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for barriers on a band below or above a level

* `y(t) = 1 - (t - 1)²` has `y' = -2 (t - 1)`, which is positive before `t = 1` and vanishes
  there: on `[0, 1]` it starts at `0` and stays at least `0` by the band barrier below `0`,
  although `y' > 0` is asked only where `-1 < y < 0`.
* `t ↦ -t` stays at most `0` from time `0`, by the band barrier above `0`.
* `t ↦ t` first reaches `1` at time `1`, where its derivative `1` is nonnegative.
* Two functions `t ↦ -t` and `t ↦ -2 t` stay below `1` from time `0`.
-/

namespace MathlibExtTest.Analysis.ODE.BandBarrier

open Set MathlibExt.Analysis.ODE.BandBarrier

example {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) : 0 ≤ 1 - (T - 1) ^ 2 := by
  have hd : ∀ t, HasDerivAt (fun s : ℝ => 1 - (s - 1) ^ 2) (-(2 * (t - 1))) t := fun t => by
    have := (((hasDerivAt_id' t).sub_const 1).pow 2).const_sub 1
    convert this using 1
    push_cast
    ring
  exact le_of_band_deriv_pos (y := fun s => 1 - (s - 1) ^ 2) (y' := fun t => -(2 * (t - 1)))
    (a := -1) hT0 (by norm_num) (fun t _ => hd t)
    (fun t ht _ h2 => by
      have : t ≠ 1 := fun h => by subst h; norm_num at h2
      have : t < 1 := lt_of_le_of_ne (ht.2.trans hT1) this
      linarith) (by norm_num)

example {T : ℝ} (hT : 0 ≤ T) : -T ≤ 0 :=
  le_of_band_deriv_neg (y := fun t => -t) (y' := fun _ => -1) (A := 1) hT one_pos
    (fun t _ => (hasDerivAt_id' t).neg) (fun _ _ _ _ => by norm_num) (by norm_num)

example : (0 : ℝ) ≤ 1 :=
  deriv_nonneg_of_first_hit (y := fun t => t) (t₀ := 0) (τ := 1) (v := 1) one_pos
    (hasDerivAt_id 1) (fun _ ht => ht.2) rfl

example {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) : (![fun s : ℝ => -s, fun s => -(2 * s)] i) t < 1 :=
  forall_lt_of_deriv_neg_at_max (F := ![fun s : ℝ => -s, fun s => -(2 * s)])
    (F' := ![fun _ => -1, fun _ => -2]) (T₀ := 0) (v := 1)
    (fun i t _ => by
      fin_cases i
      · exact (hasDerivAt_id' t).neg
      · have := ((hasDerivAt_id' t).const_mul (2 : ℝ)).neg
        convert this using 1
        · funext s
          simp
        · simp)
    (fun i => by fin_cases i <;> norm_num)
    (fun i _ _ _ _ => by fin_cases i <;> norm_num) t ht i

end MathlibExtTest.Analysis.ODE.BandBarrier

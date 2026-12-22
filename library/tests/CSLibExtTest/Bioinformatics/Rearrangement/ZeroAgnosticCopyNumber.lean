/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.ZeroAgnosticCopyNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the closed form of the zero-agnostic copy number distance: events acting on loci
with zero copies, the delta map of concrete profiles (including the empty profile), the delta
event of an event, a concrete distance computed from the closed form and realized by two events
(non-vacuity), the linear-time computation on that example, the median clause, and the
counterexample showing that the correspondence of events and delta events needs `s ≤ t`. -/

namespace CSLibExtTest.Bioinformatics.Rearrangement.ZeroAgnosticCopyNumber

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Rearrangement.ZeroAgnosticCopyNumber

/-! ### Events -/

/-- An amplification of loci `1` and `2` of a diploid profile. -/
example : event 1 2 1 ![2, 2, 2] = ![2, 3, 3] := by decide

/-- Events are zero-agnostic: an amplification of a locus with `0` copies gives it one copy. -/
example : event 0 0 1 ![0, 1] = ![1, 1] := by decide

/-- A deletion of a locus with `0` copies is applied as well, and gives it `-1` copies. -/
example : event 0 0 (-1) ![0, 1] = ![-1, 1] := by decide

/-- The event with `s = 2` and `t = 0`, so `t < s`, changes nothing. -/
example (p : Fin 3 → ℤ) : event 2 0 1 p = p := by
  funext i
  fin_cases i <;> simp [event]

/-! ### The delta map and delta events -/

/-- The padded profile of `(3, 3, 1)` is `(2, 3, 3, 1, 2)`, with adjacent differences
`(1, 0, -2, 1)`, which sum to `0`. -/
example : deltaMap ![3, 3, 1] = ![1, 0, -2, 1] := by decide

/-- The delta profile of the diploid profile `(2, 2, 2)` is `0`. -/
example : deltaMap ![2, 2, 2] = 0 := by decide

/-- The empty profile (`n = 0`) has the delta profile `(0)`, the difference of the two padding
loci. -/
example : deltaMap (![] : Fin 0 → ℤ) = ![0] := by decide

/-- The delta event `δ_{1,2,1}` maps the delta profile of `(2, 2, 2)` to the delta profile of its
image `(2, 3, 3)` under the event `c_{1,2,1}`, as Theorem 1 says. -/
example : deltaEvent 1 2 1 (deltaMap ![2, 2, 2]) = deltaMap (event 1 2 1 ![2, 2, 2]) := by
  decide

/-- The injectivity in Proposition 1 on an example: a profile whose delta profile is
`(1, 0, -2, 1)` is `(3, 3, 1)`. -/
example (p : Fin 3 → ℤ) (hp : deltaMap p = ![1, 0, -2, 1]) : p = ![3, 3, 1] :=
  zcntDist_closed_form.1.injOn trivial trivial (by rw [hp]; decide)

/-! ### The distance -/

/-- The closed form gives `d((2, 2, 2), (3, 3, 1)) = ½ (1 + 0 + 2 + 1) = 2`. -/
private theorem zcntDist_example : zcntDist ![2, 2, 2] ![3, 3, 1] = 2 := by
  have h := zcntDist_closed_form.2.2.2.2.1 (![2, 2, 2] : Fin 3 → ℤ) ![3, 3, 1]
  have hsum : ∑ i, |deltaMap ![2, 2, 2] i - deltaMap ![3, 3, 1] i| = 4 := by
    norm_num [Fin.sum_univ_succ, deltaMap]
  rw [hsum] at h
  omega

/-- Non-vacuity: the two events of the example, an amplification of loci `0` and `1` and a
deletion of locus `2`, transform `(2, 2, 2)` into `(3, 3, 1)`, so `zcntDist` is attained by an
explicit sequence of `2` events. -/
example : event 0 1 1 (event 2 2 (-1) ![2, 2, 2]) = ![3, 3, 1] := by decide

/-- The closed form gives `d((2, 2, 2), (3, 3, 3)) = ½ (1 + 0 + 0 + 1) = 1`, although the copy
numbers differ at three loci: the distance counts segments, not loci. -/
example : zcntDist ![2, 2, 2] ![3, 3, 3] = 1 := by
  have h := zcntDist_closed_form.2.2.2.2.1 (![2, 2, 2] : Fin 3 → ℤ) ![3, 3, 3]
  have hsum : ∑ i, |deltaMap ![2, 2, 2] i - deltaMap ![3, 3, 3] i| = 2 := by
    norm_num [Fin.sum_univ_succ, deltaMap]
  rw [hsum] at h
  omega

/-- `d((3, 3, 1), (3, 3, 1)) = 0`, and by symmetry `d((3, 3, 1), (2, 2, 2)) = 2`. -/
example : zcntDist ![3, 3, 1] ![3, 3, 1] = 0 ∧
    zcntDist ![3, 3, 1] ![2, 2, 2] = 2 := by
  refine ⟨(zcntDist_closed_form.2.2.2.2.2.1 _ _).2 rfl, ?_⟩
  rw [zcntDist_closed_form.2.2.2.2.2.2.1, zcntDist_example]

/-- The linear-time computation on the example returns the distance `2` with
`5 · 4 + 1 = 21` operations. -/
example :
    ((List.finRange 4).foldlM (fun acc i ↦ do
        TimeM.tick 5
        pure (acc + (deltaMap ![2, 2, 2] i - deltaMap ![3, 3, 1] i).natAbs)) 0 >>= fun S ↦ do
      TimeM.tick 1
      pure (S / 2) : TimeM ℕ ℕ) = ⟨2, 21⟩ := by
  rw [zcntDist_closed_form.2.2.2.2.2.2.2.2.1, zcntDist_example]

/-- Corollary 3 on the example: every profile `r` has
`d(r, (2, 2, 2)) + d(r, (3, 3, 1)) ≥ d((2, 2, 2), (3, 3, 1)) = 2`. -/
example (r : Fin 3 → ℤ) : 2 ≤ zcntDist r ![2, 2, 2] + zcntDist r ![3, 3, 1] := by
  have h := (zcntDist_closed_form.2.2.2.2.2.2.2.2.2 (![2, 2, 2] : Fin 3 → ℤ) ![3, 3, 1]).1.2
    ⟨r, rfl⟩
  rwa [zcntDist_example] at h

/-! ### Why Theorem 1 needs `s ≤ t` -/

/-- For `t < s` the event `c_{2,0,1}` leaves `(2, 2, 2)` unchanged, but the delta event
`δ_{2,0,1}` changes its delta profile `0`: the correspondence of Theorem 1 fails without
`s ≤ t`. -/
example : event 2 0 1 ![2, 2, 2] = ![2, 2, 2] ∧
    deltaMap (![2, 2, 2] : Fin 3 → ℤ) ≠ deltaEvent 2 0 1 (deltaMap ![2, 2, 2]) := by
  decide

end CSLibExtTest.Bioinformatics.Rearrangement.ZeroAgnosticCopyNumber

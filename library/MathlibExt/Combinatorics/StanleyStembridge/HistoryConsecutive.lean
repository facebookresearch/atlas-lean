/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.HistoryFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pair coefficients for changing two consecutive cut values

The two ways of assigning consecutive labels to different columns carry a common factor.
Their remaining multipliers are precisely the two-insertion interpolation coefficients. If
either column is already occupied, neither order contributes.
-/

namespace StanleyStembridge.History

open Maya (weight_of_mem)

/-- Scalar interpolation at a later site `x`, summing the two earlier orders of insertion
`c, d` from a diagram `S`. The later threshold separates `c` and `d`, which do not appear in
the later suffix `T`. Both diagrams contain the occupied origin. -/
public theorem consecutive_scalar (S T : Finset ℕ) (hs : 0 ∈ S) (ht : 0 ∈ T) {c d : ℕ}
    (hcT : c ∉ T) (hdT : d ∉ T) (x : ℕ) :
    let U := Maya.weight S c * Maya.weight (insert c S) d
    let V := Maya.weight S d * Maya.weight (insert d S) c
    2 * (U * Maya.weight (insert d T) x + V * Maya.weight (insert c T) x) =
      (U * Maya.weight (insert c (insert d T)) x + V * Maya.weight (insert d (insert c T)) x) +
      (U * Maya.weight T x + V * Maya.weight T x) := by
  dsimp only
  by_cases hcd : c = d
  · subst d; simp [weight_of_mem (Finset.mem_insert_self ..)]
  by_cases hc : c ∈ S
  · simp [weight_of_mem hc, weight_of_mem (Finset.mem_insert_of_mem (b := d) hc)]
  by_cases hd : d ∈ S
  · simp [weight_of_mem hd, weight_of_mem (Finset.mem_insert_of_mem (b := c) hd)]
  let A := ((c : ℚ) - d - 1) / (c - d)
  let B := ((d : ℚ) - c - 1) / (d - c)
  let Z := Maya.weight (insert d S) c * Maya.weight (insert c S) d
  have hab : A + B = 2 := by
    have hn : (c : ℚ) ≠ d := by exact_mod_cast hcd
    dsimp [A, B]
    field_simp [sub_ne_zero.mpr hn, sub_ne_zero.mpr hn.symm]
    ring
  have hU : Maya.weight S c * Maya.weight (insert c S) d = Z * A := by
    rw [Maya.weight_insert hs hd hcd]; dsimp [Z, A]; ring
  have hV : Maya.weight S d * Maya.weight (insert d S) c = Z * B := by
    rw [Maya.weight_insert hs hc (Ne.symm hcd)]; dsimp [Z, B]; ring
  have htot : A * Maya.weight (insert d T) x + B * Maya.weight (insert c T) x =
      Maya.weight (insert c (insert d T)) x + Maya.weight T x :=
    Maya.weight_two_inserts ht hcT hdT hcd x
  have hlocal : 2 * (A * Maya.weight (insert d T) x + B * Maya.weight (insert c T) x) =
      (A + B) * (Maya.weight (insert c (insert d T)) x + Maya.weight T x) := by rw [hab, htot]
  rw [hU, hV, Finset.insert_comm d c T]
  linear_combination Z * hlocal

end StanleyStembridge.History

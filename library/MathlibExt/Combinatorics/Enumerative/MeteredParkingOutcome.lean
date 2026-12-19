/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MeteredParkingFunctions

/-!
# Computing metered parking outcomes

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking Functions*,
  INTEGERS 25 (2025), Article A73, Section 1 (the metered parking scheme).
* The one-arrival calculation generalizes the fold-append calculation in
  `meteredOutcome_one_append` in `MathlibExt.Combinatorics.Enumerative.OneMeteredParkingFunctions`
  from meter length one to every meter length.
-/

namespace MetaMathlibExt

/-- **Outcome for one car.** With any meter length, the only car parks at its preferred
spot `a` if `a < n`, and fails otherwise. -/
public theorem meteredOutcome_singleton (t n a : ℕ) :
    meteredOutcome t n [a] = [if a < n then some a else none] := by
  by_cases h : a < n
  · have hlen : n - a = n - a - 1 + 1 := by omega
    simp only [meteredOutcome, List.foldl_cons, List.foldl_nil, List.drop_nil, List.filterMap_nil,
      List.nil_append, ite_eq_left h]
    rw [hlen, List.range'_succ, List.find?_cons_of_pos (by simp)]
  · simp [meteredOutcome, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h), h]

/-- **Outcome after one more arrival.** Append the least unoccupied spot at or above `a`
and below `n`, or `none` if there is no such spot. Only the last `t` outcomes before the
arrival determine which spots are occupied. -/
public theorem meteredOutcome_append_singleton (t n : ℕ) (prefs : List ℕ) (a : ℕ) :
    meteredOutcome t n (prefs ++ [a]) =
      let out := meteredOutcome t n prefs
      out ++ [(List.range' a (n - a)).find?
        (fun s => decide (s ∉ (out.drop (out.length - t)).filterMap id))] := by
  simp only [meteredOutcome, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

end MetaMathlibExt

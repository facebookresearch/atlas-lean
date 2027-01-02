/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.Propagation
import Mathlib.Tactic

/-!
# The finite range of the slope check

For inputs below the cutoff with twist zero or one at five, seven and
eleven, the principal part suffices beyond degrees 6, 8 and 56, respectively. Inside those
ranges we use the inverse of the Fourier degree map to address
the basis by its pivots.
-/

namespace MathlibExt.PartitionCongruences

/-- The final Fourier degree to be checked at the three levels. -/
@[expose] public def depth (p : ℕ) := if p = 11 then 56 else if p = 5 then 6 else 8

/-- The pole index corresponding to a positive Fourier degree. -/
@[expose] public def indexAt (p k : ℕ) :=
  if p = 11 then
    if k % 5 = 0 then k else if k % 5 = 4 then k + 2 else k + 1
  else k

/-- The required divisibility exponent for the coordinate of index
`n` in a step with twist `e` and input index `m`. -/
@[expose] public def needed (p e m n : ℕ) := slope p n + gain p e m - slope p m

/-- The exponent supplied by the bound at the second cusp. -/
@[expose] public def supplied (p e m n : ℕ) := cost p n - (cost p m + 1 + e)

variable {p e m n k : ℕ}

/-- A positive degree specifies an allowed index with that degree. -/
public theorem index_degree (p : ℕ) (hk : 0 < k) :
    start p ≤ indexAt p k ∧ degree p (indexAt p k) = k := by
  unfold indexAt degree start
  split_ifs <;> omega

/-- On the allowed positive indices, taking the degree and then
its associated pole index recovers the original index. -/
public theorem index_pole (hn : start p ≤ n) : indexAt p (degree p n) = n := by
  obtain ⟨ha, hb⟩ := index_degree p (degree_pos hn)
  exact degree_inj ha hn hb

/-- The supported levels for the finite estimates. -/
@[expose] public def Supported (p : ℕ) := p = 5 ∨ p = 7 ∨ p = 11

/-- For inputs below the cutoff at five, seven or eleven and twist
zero or one, the second cusp estimate suffices beyond the specified
Fourier degree. -/
public theorem Supported.tail (hp : Supported p) (he : e ≤ 1) (hm : m < cutoff p)
    (hn : depth p < degree p n) : needed p e m n ≤ supplied p e m n := by
  rcases hp with rfl | rfl | rfl <;>
    norm_num [cutoff, start, width, depth, degree, supplied, cost, needed, slope, gain] at * <;>
    (try split_ifs at *) <;> omega

end MathlibExt.PartitionCongruences

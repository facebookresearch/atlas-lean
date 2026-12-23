/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.NumberTheory.FLT.FourDifference

/-!
# The only positive triangular fourth power

This file restates `Nat.exists_sum_Icc_eq_pow_four_iff` with the triangular number written as a
sum over `Finset.range (m + 1)` and the fourth root named.

## References

* Keith Conrad, *Proofs by descent*, Corollary 3.13 and proof, pp. 8–9,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descent.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **One is the only positive triangular fourth power.**
For positive $m$ and a natural number $t$, the sum $1+2+\dots+m$ equals $t^4$ exactly
when $m=t=1$. In the formal sum the extra term at index zero is zero. This is a corollary of
`Nat.exists_sum_Icc_eq_pow_four_iff`.

Source: Keith Conrad, *Proofs by descent*, Corollary 3.13 and proof, pp. 8–9,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descent.pdf>. -/
public theorem triangular_fourth_power (m t : ℕ) (hm : 0 < m) :
    (∑ i ∈ Finset.range (m + 1), i) = t ^ 4 ↔ m = 1 ∧ t = 1 := by
  have hs : (∑ i ∈ Finset.range (m + 1), i) = ∑ i ∈ Finset.Icc 1 m, i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [zero_add]
    rfl
  rw [hs]
  constructor
  · intro h
    have h1 := (Nat.exists_sum_Icc_eq_pow_four_iff hm).mp ⟨t, h⟩
    subst h1
    refine ⟨rfl, ?_⟩
    have h4 : t ^ 4 = 1 := by simpa using h.symm
    simpa using h4
  · rintro ⟨rfl, rfl⟩
    rfl

end MathlibExt.NumberTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Sum and product of exponential generating functions

Pointwise addition of sequences gives addition of their exponential generating functions
(Proposition 2). For the product rule (Proposition 3), group subsets by cardinality to get
binomial coefficients. The factorial identity for those coefficients then gives the
Cauchy product over `ℚ`.

## References

* Ian R. Harris and Ryan P. A. McShane, "Counting Tournaments with a Specified Number of
  Circular Triads", *Journal of Integer Sequences* 27 (2024), Article 24.8.7, p. 4,
  Propositions 2 and 3 (<https://cs.uwaterloo.ca/journals/JIS/VOL27/McShane/mcshane1.html>).
-/

namespace MathlibExt.GraphTheory.TournamentScoreSequenceWanted

/-- **Proposition 2**: if `c_n = a_n + b_n` counts the
structures on `n` labeled players split into two disjoint
cases, then the exponential generating functions satisfy
`C(x) = A(x) + B(x)`.

Source: Ian R. Harris and Ryan P. A. McShane, "Counting
Tournaments with a Specified Number of Circular
Triads", Journal of Integer Sequences 27 (2024), Article 24.8.7, Proposition 2
(`jis-2024-24.8.7-prop-2`). -/
public theorem egf_add (a b c : ℕ → ℕ)
    (hc : ∀ n, c n = a n + b n) :
    PowerSeries.mk (fun n => (c n : ℚ) / n.factorial) =
      PowerSeries.mk (fun n => (a n : ℚ) / n.factorial) +
        PowerSeries.mk (fun n => (b n : ℚ) / n.factorial) := by
  ext n
  simp only [map_add, PowerSeries.coeff_mk, hc n, Nat.cast_add, add_div]

/-- **Proposition 3**: if `a_k` and `b_k` count the
`α`- and `β`-structures on `k` labeled players and `c_n`
counts the ways to split `{1, …, n}` into sets `S₁`, `S₂`
and place an `α`-structure on `S₁` and a `β`-structure on
`S₂` (so `c_n = ∑_{S₁ ⊆ [n]} a_{|S₁|} b_{n - |S₁|}`), then
`C(x) = A(x) B(x)` for the exponential generating
functions.

Source: Ian R. Harris and Ryan P. A. McShane, "Counting
Tournaments with a Specified Number of Circular
Triads", Journal of Integer Sequences 27 (2024), Article 24.8.7, Proposition 3
(`jis-2024-24.8.7-prop-3`). -/
public theorem egf_mul (a b c : ℕ → ℕ)
    (hc : ∀ n, c n = ∑ S ∈ (Finset.range n).powerset,
      a S.card * b (n - S.card)) :
    PowerSeries.mk (fun n => (c n : ℚ) / n.factorial) =
      PowerSeries.mk (fun n => (a n : ℚ) / n.factorial) *
        PowerSeries.mk (fun n => (b n : ℚ) / n.factorial) := by
  ext n
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hc n, Nat.cast_sum, Finset.sum_powerset, Finset.card_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Nat.cast_mul]
  rw [Finset.sum_powersetCard k (Finset.range n)
    (fun i => (a i : ℚ) * (b (n - i) : ℚ)), Finset.card_range, nsmul_eq_mul,
    div_mul_div_comm]
  have hpos (i : ℕ) : (i.factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfact : (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  apply (div_eq_div_iff (hpos n) (mul_ne_zero (hpos k) (hpos (n - k)))).2
  rw [← hfact]
  ring

end MathlibExt.GraphTheory.TournamentScoreSequenceWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.Divisors
import MathlibExt.NumberTheory.CrootUnitFractions.DivisorHost
import MathlibExt.NumberTheory.CrootUnitFractions.FourierExtraction
import MathlibExt.NumberTheory.CrootUnitFractions.IntervalCore

/-!
# Monochromatic unit fraction sums among divisors

A finite family of squarefree denominators has enough reciprocal mass to force a dense
color class. The short-window property and finite Fourier counting give a unit sum in
that class. Twice the family's least common multiple is a single host for all colorings.

The target statement is from UnsolvedMath v1.8.0, record UM-30006694 (`EP-45`), CC BY 4.0.
The proof uses the argument of [E. S. Croot III, *On a coloring conjecture about unit
fractions* (§§1, 3–6)][croot2003unitfractions], with a direct squarefree construction.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MonochromaticDivisorUnitFractionsErdosProblem45Wanted

open MathlibExt.NumberTheory.CrootUnitFractions

/-- Erdős Problem 45: for every `k ≥ 2` there is `n` such that every `k`-colouring of the divisors
`1 < d < n` of `n` has a monochromatic set `D` of such divisors with `∑_{d ∈ D} 1/d = 1`. -/
def divisorColouringUnitFractionSum : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, ∀ c : ℕ → Fin k,
    ∃ D ⊆ n.divisors.filter fun d => 1 < d ∧ d < n,
      (∃ i : Fin k, ∀ d ∈ D, c d = i) ∧ ∑ d ∈ D, (1 : ℚ) / d = 1

/--
**Monochromatic unit fraction sums among the divisors of a single integer.**
For every $k \ge 2$ there is a natural number $n$ such that for every colouring of the divisors $d$
of $n$ with $1 < d < n$ by $k$ colours, some set $D$ of such divisors, all of one colour, has
$\sum_{d \in D} 1/d = 1$.

It asserts the proposition [Erdős Problem 45 (monochromatic unit fraction sums among
divisors)](divisor-colouring-unit-fraction-sum.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #45, https://www.erdosproblems.com/45 (page read 11 December
  2026, in a stored copy of 28 November 2026; records: "This follows from the colouring result of
  Croot [Cr03].").
- E. S. Croot III, On a coloring conjecture about unit fractions, Ann. of Math. (2) (2003),
  545–556.
-/
public theorem divisorColouringUnitFractionSum_holds : divisorColouringUnitFractionSum := by
  intro k _
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp eventually_exists_interval_core
  obtain ⟨B, hB, F, hF, hmass⟩ := exists_admissible_family_of_mass_gt ((k : ℝ) * 6) (max 4 B₀)
  have hfour := (le_max_left 4 B₀).trans hB
  refine exists_monochromatic_divisor_sum_of_mass (S := F) (τ := 6) ?_ hmass ?_
  · intro d hd
    exact ((by omega : 1 < B).trans_le (Nat.le_self_pow (by decide : 140 ≠ 0) B)).trans_le
      (hF d hd).2.1
  · intro C hCF hC
    obtain ⟨D, hDC, hc⟩ := hB₀ B ((le_max_right _ _).trans hB) C (fun n hn ↦ hF n (hCF hn)) hC
    obtain ⟨s, hs, hsum⟩ := exists_unit_subset_of_intervalCore hfour
      (fun n hn ↦ hF n (hCF (hDC hn))) hc
    exact ⟨s, hs.trans hDC, hsum⟩

end MathlibExt.NumberTheory.MonochromaticDivisorUnitFractionsErdosProblem45Wanted

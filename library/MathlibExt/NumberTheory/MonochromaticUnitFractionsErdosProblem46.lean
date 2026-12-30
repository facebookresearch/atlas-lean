/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.UpperDensityUnitSumErdosProblem298

/-!
# Monochromatic Egyptian fractions for 1 (Erdős Problem 46)

Every finite colouring of the integers `≥ 2` has a monochromatic finite set of distinct
integers whose reciprocals sum to `1`.

Source: T. F. Bloom, Erdős Problems, Problem #46, https://www.erdosproblems.com/46 (status PROVED
(LEAN)). UnsolvedMath record UM-30006695 (`EP-46`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Colourings are maps `ℕ → Fin r`; only their values at integers `≥ 2` matter. Compared with the
formal-conjectures statement `ErdosProblems/46.lean` (equivalent; no code imported).
-/

namespace MathlibExt.NumberTheory.MonochromaticUnitFractionsErdosProblem46Wanted

public section

/-- Erdős Problem 46: every colouring of the integers `≥ 2` with finitely many colours has a
monochromatic solution of `1 = 1/n₁ + ⋯ + 1/n_k` with `2 ≤ n₁ < ⋯ < n_k`. -/
def colouringUnitFractionSum : Prop :=
  ∀ r : ℕ, ∀ c : ℕ → Fin r, ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧
    (∃ i : Fin r, ∀ n ∈ S, c n = i) ∧ ∑ n ∈ S, (1 : ℚ) / n = 1

end

open Filter UpperDensityUnitSumErdosProblem298Wanted

/-- For every colouring `c` of the natural numbers with `r ≥ 1` colours, some colour `i` satisfies
`N / (2 r) ≤ |{n ∈ [1, N] : 2 ≤ n, c n = i}|` for infinitely many `N`. -/
private lemma exists_colour_frequently_le_ncard {r : ℕ} (hr : 0 < r) (c : ℕ → Fin r) :
    ∃ i : Fin r, ∃ᶠ N : ℕ in atTop,
      1 / (2 * r : ℝ) * N ≤ ({n : ℕ | 2 ≤ n ∧ c n = i} ∩ Set.Icc 1 N).ncard := by
  -- There are finitely many colours, so it is enough to find a suitable one for each `N ≥ 2`.
  refine frequently_exists.mp (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop 2] with N hN
  -- Pigeonhole on `[2, N]`: some colour has at least `(N - 1) / r ≥ N / (2 r)` elements there.
  have hle : (Finset.univ : Finset (Fin r)).card • (1 / (2 * r : ℝ) * N) ≤
      ((Finset.Icc 2 N).card : ℝ) := by
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.card_Icc, Nat.cast_sub (by omega)]
    push_cast
    field_simp
    linarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun n _ => Finset.mem_univ (c n)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩ hle
  have hset : ({n : ℕ | 2 ≤ n ∧ c n = i} ∩ Set.Icc 1 N) =
      ({n ∈ Finset.Icc 2 N | c n = i} : Finset ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.coe_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hc⟩, -, hle⟩
      exact ⟨⟨h2, hle⟩, hc⟩
    · rintro ⟨⟨h2, hle⟩, hc⟩
      exact ⟨⟨h2, hc⟩, by omega, hle⟩
  exact ⟨i, by rwa [hset, Set.ncard_coe_finset]⟩

/-- Unit sums in sets of positive upper density imply monochromatic unit sums. -/
private theorem colouringUnitFractionSum_of_positiveUpperDensityHasUnitSum
    (h : positiveUpperDensityHasUnitSum) : colouringUnitFractionSum := by
  intro r c
  have hr : 0 < r := (Nat.zero_le _).trans_lt (c 0).isLt
  -- Apply the hypothesis to the integers `≥ 2` of a colour that is dense along infinitely many `N`.
  obtain ⟨i, hi⟩ := exists_colour_frequently_le_ncard hr c
  obtain ⟨S, hS, hsum⟩ := h {n | 2 ≤ n ∧ c n = i} (fun h0 => absurd h0.1 (by decide))
    ⟨1 / (2 * r), by positivity, hi⟩
  exact ⟨S, fun n hn => (hS hn).1, ⟨i, fun n hn => (hS hn).2⟩, hsum⟩

/--
Resolved true: Croot proved that every finite colouring of the integers `≥ 2` has a monochromatic
solution of `1 = ∑ 1/nᵢ` with distinct `nᵢ` (indeed infinitely many disjoint ones, per
erdosproblems.com/46; not proved here); erdosproblems.com/46 lists the problem as proved. Source: T.
F. Bloom, Erdős Problems, Problem #46, https://www.erdosproblems.com/46 (status PROVED (LEAN));
resolution: E. S. Croot III, On a coloring conjecture about unit fractions, Ann. of Math. (2) 157
(2003), 545-556, erdosproblems.com/46: yes, as proved by Croot; indeed infinitely many disjoint
solutions.
-/
public theorem colouringUnitFractionSum_holds : colouringUnitFractionSum :=
  colouringUnitFractionSum_of_positiveUpperDensityHasUnitSum positiveUpperDensityHasUnitSum_holds

end MathlibExt.NumberTheory.MonochromaticUnitFractionsErdosProblem46Wanted

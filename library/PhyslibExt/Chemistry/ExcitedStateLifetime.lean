/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import PhyslibExt.Chemistry.Kinetics.RateLaws

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifetime of an excited state

First-order rate constants determine the total and radiative lifetimes of an excited state.

## i. Overview

`WantedExt.Chemistry.excitedStateLifetime` takes the reciprocal of the sum over all channels;
`WantedExt.Chemistry.radiativeLifetime` sums over only the radiative channels before taking
the reciprocal.

## ii. Key results

`WantedExt.Chemistry.excitedStateLifetime_firstOrder` shows that, for nonnegative rates
with positive sum and a positive initial population obeying the first-order equation,
the population at the lifetime `τ` is `c0 / Real.exp 1`. It also shows that the half-life
`τ * Real.log 2` halves the population and is the unique nonnegative halving time.
When the radiative rates have a positive sum, it gives `τ ≤ τ₀`, with equality exactly
when every non-radiative rate is zero.

## iii. Table of contents

- A. Lifetimes and first-order decay

## iv. References

Silvia E. Braslavsky, *Glossary of terms used in photochemistry, 3rd edition
(IUPAC Recommendations 2006)*, Pure and Applied Chemistry 79 (2007) 293–465,
https://doi.org/10.1351/pac200779030293 (readable copy:
https://publications.iupac.org/pac/pdf/2007/pdf/7903x0293.pdf), entry “lifetime, s”, p. 363,
with its mathematical definition and its notes on non-first-order decay and on half-life,
and entry “radiative lifetime, s”, p. 411, which takes the sum over radiative steps when
there is more than one; table of symbols, rows “lifetime” (p. 448: `τ = 1/∑ i, k i`, unit s)
and “radiative lifetime” and “rate constant for radiative step” (p. 452: `τ₀ = 1/k_r` in s,
`k_r` in `s⁻¹`). The cited entries do not prove uniqueness of the nonnegative halving time
or the radiative-lifetime inequality and its equality criterion.
-/

public section

namespace WantedExt.Chemistry

open scoped BigOperators

/-! ## A. Lifetimes and first-order decay -/

/-- Lifetime of an excited state from its first-order rate constants: `1 / ∑ i, k i`.
Meaningful for `0 < ∑ i, k i`, which `excitedStateLifetime_firstOrder` assumes; for
`∑ i, k i = 0` (in particular with no decay channel) Lean's division returns `0`.
As in `Chemistry.Kinetics.rateGroup`, quantities are numerical values in consistently chosen
units (`s⁻¹` for each `k i`, `s` for the lifetime); dimensions are not tracked. -/
public noncomputable def excitedStateLifetime {I : Type*} [Fintype I] (k : I → ℝ) : ℝ :=
  1 / ∑ i, k i

/-- Radiative lifetime from the radiative rate constants: `1 / ∑ i ∈ S, k i`, the lifetime
the state would have if the radiative channels `S` were its only channels. Meaningful for
`0 < ∑ i ∈ S, k i`, which the comparison in `excitedStateLifetime_firstOrder` assumes;
with no radiative channel (`S = ∅`) or all radiative rate constants zero the sum is `0`
and Lean's division returns `0`, and the comparison is empty. Units as in
`excitedStateLifetime` (`s⁻¹` for `k`, `s` for the lifetime). -/
public noncomputable def radiativeLifetime {I : Type*} [Fintype I]
    (k : I → ℝ) (S : Finset I) : ℝ :=
  1 / ∑ i ∈ S, k i

/-- **First-order decay and radiative comparison for the lifetime of an excited state.** An
excited molecular entity decaying by first-order processes with rate constants `k i ≥ 0`, `i` in
a finite type `I` generalizing `1, ..., m`,
whose sum `K = ∑ i, k i` is positive, has lifetime `τ = 1 / K`. A population prepared
with `c0 > 0` and obeying `HasDerivAt c (-K * c t) t` for `0 ≤ t` with `c 0 = c0` satisfies
`c τ = c0 / e` with `e = Real.exp 1`, and the half-life is
`Chemistry.Kinetics.halfLife .firstOrder K c0 = τ * Real.log 2 = Real.log 2 / K`, with
`c (τ * Real.log 2) = c0 / 2` (`Chemistry.Kinetics.firstOrderSol_halfLife` at `A0 = c0`,
`k = K`), and that halving time is unique among nonnegative times.

If the radiative channels `S` sum to `Kr = ∑ i ∈ S, k i > 0`, the radiative lifetime is
`τ₀ = 1 / Kr`, the lifetime the state would have if those were its only channels; then
`τ ≤ τ₀`, with equality exactly when every non-radiative rate constant is zero
(`∀ i ∉ S, k i = 0`). With no radiative channel or all radiative rate constants zero,
`Kr = 0`, `τ₀` is not finite (`1 / 0 = 0` in Lean) and the comparison is empty.

The positivity of `K` is needed: with no decay channel (`I` empty, hence `K = 0`) there is
no lifetime. As in `Chemistry.Kinetics.rateGroup`, quantities are numerical values in
consistently chosen units (`s⁻¹` for rate constants, `s` for lifetimes); dimensions are not
tracked. The statement is tied to first-order kinetics; for non-first-order decay the source
reserves `lifetime` for the first-order case and calls an initial or mean time a decay time.

Sources: Silvia E. Braslavsky, *Glossary of terms used in photochemistry, 3rd edition
(IUPAC Recommendations 2006)*, Pure and Applied Chemistry 79 (2007) 293–465,
https://doi.org/10.1351/pac200779030293 (readable copy:
https://publications.iupac.org/pac/pdf/2007/pdf/7903x0293.pdf), entry “lifetime, s”, p. 363,
with its mathematical definition and its notes on non-first-order decay and on half-life,
and entry “radiative lifetime, s”, p. 411, which takes the sum over radiative steps when
there is more than one; table of symbols, rows “lifetime” (p. 448: `τ = 1/∑ i, k i`, unit s)
and “radiative lifetime” and “rate constant for radiative step” (p. 452: `τ₀ = 1/k_r` in s,
`k_r` in `s⁻¹`). The cited entries do not prove uniqueness of the nonnegative halving time
or the radiative-lifetime inequality and its equality criterion. -/
public theorem excitedStateLifetime_firstOrder
    {I : Type*} [Fintype I]
    (k : I → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hK : 0 < ∑ i, k i)
    (c0 : ℝ) (hc0 : 0 < c0)
    (c : ℝ → ℝ)
    (hc : ∀ t, 0 ≤ t → HasDerivAt c (-(∑ i, k i) * c t) t)
    (hc0' : c 0 = c0)
    (S : Finset I) :
    let K := ∑ i, k i
    let τ := excitedStateLifetime k
    let Kr := ∑ i ∈ S, k i
    let τ₀ := radiativeLifetime k S
    c τ = c0 / Real.exp 1 ∧
    Chemistry.Kinetics.halfLife .firstOrder K c0 = τ * Real.log 2 ∧
    Real.log 2 / K = τ * Real.log 2 ∧
    c (τ * Real.log 2) = c0 / 2 ∧
    (∀ t, 0 ≤ t → c t = c0 / 2 → t = τ * Real.log 2) ∧
    (0 < Kr → τ ≤ τ₀ ∧ (τ = τ₀ ↔ ∀ i ∉ S, k i = 0))
    := by
  classical
  dsimp only
  let K := ∑ i, k i
  have hKne : K ≠ 0 := hK.ne'
  have htime : Real.log 2 / K = excitedStateLifetime k * Real.log 2 := by
    simp only [excitedStateLifetime, div_eq_mul_inv, one_mul]
    ring
  have hsol := Chemistry.Kinetics.firstOrderSol_unique c0 K c hc hc0'
  refine ⟨?_, htime, htime, ?_, ?_, ?_⟩
  · rw [hsol (excitedStateLifetime k) (by exact (one_div_pos.mpr hK).le)]
    have harg : -K * excitedStateLifetime k = -(1 : ℝ) := by
      change -K * (1 / K) = -1
      simp only [one_div, neg_mul, mul_inv_cancel₀ hKne]
    rw [Chemistry.Kinetics.firstOrderSol, harg, Real.exp_neg, div_eq_mul_inv]
  · rw [← htime, hsol _ (by positivity)]
    exact Chemistry.Kinetics.firstOrderSol_halfLife c0 K hK hc0
  · intro t ht hhalf
    rw [← htime]
    exact Chemistry.Kinetics.firstOrderSol_halfLife_unique c0 K t hK hc0
      ((hsol t ht).symm.trans hhalf)
  · intro hKr
    have hsub : S ⊆ Finset.univ := Finset.subset_univ S
    have hle : ∑ i ∈ S, k i ≤ K :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hk i)
    refine ⟨one_div_le_one_div_of_le hKr hle, ?_⟩
    have heq : excitedStateLifetime k = radiativeLifetime k S ↔ K = ∑ i ∈ S, k i := by
      change 1 / K = 1 / (∑ i ∈ S, k i) ↔ K = ∑ i ∈ S, k i
      simp only [one_div, inv_inj]
    rw [heq]
    constructor
    · intro h i hi
      have hsum : ∑ j ∈ Finset.univ \ S, k j = 0 := by
        have hsplit := Finset.sum_sdiff (f := k) hsub
        change (∑ j ∈ Finset.univ \ S, k j) + (∑ j ∈ S, k j) = K at hsplit
        rw [h] at hsplit
        exact add_right_cancel (hsplit.trans (zero_add _).symm)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hk j)).mp hsum i
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
    · intro h
      exact (Finset.sum_subset hsub (fun i _ hi => h i hi)).symm

end WantedExt.Chemistry

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

namespace Cslib.Bioinformatics.CRN

open Finset

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-!
# Chemical reaction networks: Gillespie direct method (abstract)

Abstract formalization of the classical stochastic simulation algorithm (SSA)
direct method as a deterministic function of uniform inputs, following
Gillespie, D. T. "Exact stochastic simulation of coupled chemical reactions."
Journal of Physical Chemistry 81(25), 1977.

Reactions are indexed by a type `ρ` over a `ReactionNetwork` (reactant and
product stoichiometries `src`/`prod`) with a separate rate function
`k : ρ → ℝ`. This layer covers only the combinatorial core: mass-action
propensities, the firing update, and the direct-method step
`(waiting time, reaction, new state)` as a function of two uniform draws.
Explicit non-goals: measure theory, continuous-time Markov chain path laws,
and tau-leaping or other approximations.

Propensities and firing updates are `ReactionNetwork.propensity` and
`ReactionNetwork.fire` from
`MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction` (the same
constants the SystemsBiology development uses; Anderson-Craciun-Kurtz
convention: the rate constant absorbs the factorial, so there is no division).
Their basic facts, `ReactionNetwork.propensity_nonneg` and
`ReactionNetwork.propensity_eq_zero_of_not_le`, come from the same shared module.
-/

/-- Total propensity `a0`: sum of propensities over a finite reaction list. -/
noncomputable def totalPropensity {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (rs : List ρ)
    (x : S → ℕ) : ℝ :=
  (rs.map (fun r => N.propensity k r x)).sum

theorem totalPropensity_nonneg {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (hk : ∀ r, 0 ≤ k r)
    (rs : List ρ) (x : S → ℕ) : 0 ≤ totalPropensity N k rs x := by
  unfold totalPropensity
  exact List.sum_nonneg (List.forall_mem_map.mpr fun r _ => N.propensity_nonneg hk r x)

theorem totalPropensity_eq_zero_iff {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (hk : ∀ r, 0 ≤ k r)
    (rs : List ρ) (x : S → ℕ) :
    totalPropensity N k rs x = 0 ↔ ∀ r ∈ rs, N.propensity k r x = 0 := by
  unfold totalPropensity
  constructor
  · intro h r hr
    exact List.all_zero_of_le_zero_le_of_sum_eq_zero
      (List.forall_mem_map.mpr fun a _ => N.propensity_nonneg hk a x) h (List.mem_map_of_mem hr)
  · exact fun h => List.sum_eq_zero (List.forall_mem_map.mpr h)

/-- First reaction whose cumulative propensity reaches `thresh`, by recursion
over the list (upper-inclusive inverse CDF, Gillespie 1977 direct method):
selects the first index with `thresh ≤ cumulative` and positive propensity.
Total: returns `none` on `[]`. For nonnegative rates (`0 ≤ k r` for all `r`),
a threshold above the total propensity is never reached (`none`; in
particular `u2 * a0 > a0`, i.e. `u2 > 1` with `a0 > 0`), while a positive
threshold at or below the total always selects a reaction. A threshold above the
total can still be reached with signed rates, but a positive threshold at or
below the total selects a reaction for any rates: the first cumulative
propensity that reaches a positive threshold has a positive increment, and
`selectAux_some_of_le_total` proves it for any rates. -/
noncomputable def selectAux {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (rs : List ρ) (x : S → ℕ)
    (thresh : ℝ) : Option ρ :=
  match rs with
  | [] => none
  | r :: rest =>
    if thresh ≤ N.propensity k r x ∧ 0 < N.propensity k r x then some r
    else selectAux N k rest x (thresh - N.propensity k r x)

theorem selectAux_nil {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (x : S → ℕ) (thresh : ℝ) :
    selectAux N k ([] : List ρ) x thresh = none := rfl

theorem selectAux_cons {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (r : ρ) (rest : List ρ) (x : S → ℕ) (thresh : ℝ) :
    selectAux N k (r :: rest) x thresh =
      (if thresh ≤ N.propensity k r x ∧ 0 < N.propensity k r x then some r
        else selectAux N k rest x (thresh - N.propensity k r x)) := rfl

/-- Selection soundness: a selected reaction has positive propensity, for any
threshold (positivity follows from the selection condition alone). -/
theorem selectAux_some_pos {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (rs : List ρ) (x : S → ℕ) (thresh : ℝ) (r : ρ)
    (hsel : selectAux N k rs x thresh = some r) :
    0 < N.propensity k r x := by
  induction rs generalizing thresh with
  | nil => simp [selectAux_nil] at hsel
  | cons head rest ih =>
    rw [selectAux_cons] at hsel
    split_ifs at hsel with h
    · cases hsel
      exact h.2
    · exact ih _ hsel

/-- A selected reaction comes from the reaction list. -/
theorem selectAux_mem {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (rs : List ρ) (x : S → ℕ) (thresh : ℝ) (r : ρ)
    (hsel : selectAux N k rs x thresh = some r) : r ∈ rs := by
  induction rs generalizing thresh with
  | nil => simp [selectAux_nil] at hsel
  | cons head rest ih =>
    rw [selectAux_cons] at hsel
    split_ifs at hsel
    · cases hsel
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ hsel)

/-- For nonnegative rates, a threshold above the total propensity is never
reached: selection returns `none`. -/
theorem selectAux_none_of_total_lt {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (hk : ∀ r, 0 ≤ k r)
    (rs : List ρ) (x : S → ℕ) (thresh : ℝ)
    (h : totalPropensity N k rs x < thresh) :
    selectAux N k rs x thresh = none := by
  induction rs generalizing thresh with
  | nil => rw [selectAux_nil]
  | cons head rest ih =>
    change N.propensity k head x + totalPropensity N k rest x < thresh at h
    have hhead : N.propensity k head x < thresh :=
      lt_of_le_of_lt (le_add_of_nonneg_right (totalPropensity_nonneg N k hk rest x)) h
    rw [selectAux_cons, ite_eq_right (fun hcond => hhead.not_ge hcond.1)]
    exact ih _ (lt_sub_iff_add_lt'.mpr h)

/-- For any rates, a positive threshold at or below the total
propensity always selects a reaction. -/
theorem selectAux_some_of_le_total {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (rs : List ρ) (x : S → ℕ) (thresh : ℝ)
    (hpos : 0 < thresh) (hle : thresh ≤ totalPropensity N k rs x) :
    ∃ r, selectAux N k rs x thresh = some r := by
  induction rs generalizing thresh with
  | nil => exact (hpos.not_ge hle).elim
  | cons head rest ih =>
    change thresh ≤ N.propensity k head x + totalPropensity N k rest x at hle
    rw [selectAux_cons]
    split_ifs with hcond
    · exact ⟨head, rfl⟩
    · have hlt : N.propensity k head x < thresh :=
        lt_of_not_ge fun ht => hcond ⟨ht, hpos.trans_le ht⟩
      exact ih _ (sub_pos.mpr hlt) (sub_le_iff_le_add'.mpr hle)

/-- Direct-method step as a function of uniforms `u1 u2`, with draw domains
`0 < u1 ≤ 1` and `0 < u2 ≤ 1`: `step` is `none` when the total weight `a0` is
zero. For nonnegative rates (`0 ≤ k r` for all `r`), a zero total means every
listed reaction has zero propensity (`totalPropensity_eq_zero_iff`), a state
absorbing for the listed reactions; with in-range draws `none` happens exactly
there (`step_eq_none_iff`). With signed rates `none` does not imply absorption:
the total can cancel to zero while a listed reaction has positive propensity,
and selection can also fail at a nonzero total. For nonnegative rates, a
positive total gives `(τ, r, N.fire r x)` with `τ = log (1 / u1) / a0`
and `r` the first reaction whose cumulative propensity reaches `u2 * a0`
(upper-inclusive inverse CDF). Out-of-range `u2` (nonnegative rates, positive
total): `u2 ≤ 0` selects the first positive-propensity reaction (a threshold at
or below zero is reached immediately); `u2 > 1` yields `none` (a threshold above
the total is never reached). -/
noncomputable def step {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (rs : List ρ) (x : S → ℕ)
    (u1 u2 : ℝ) : Option (ℝ × ρ × (S → ℕ)) :=
  let a0 := totalPropensity N k rs x
  if a0 = 0 then none
  else
    match selectAux N k rs x (u2 * a0) with
    | none => none
    | some r => some (Real.log (1 / u1) / a0, r, N.fire r x)

theorem step_eq {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (rs : List ρ) (x : S → ℕ)
    (u1 u2 : ℝ) :
    step N k rs x u1 u2 =
      (if totalPropensity N k rs x = 0 then none
        else match selectAux N k rs x (u2 * totalPropensity N k rs x) with
          | none => none
          | some r =>
            some (Real.log (1 / u1) / totalPropensity N k rs x, r,
              N.fire r x)) := rfl

/-- Soundness core: for nonnegative rates and `0 < u1 ≤ 1`, a successful step
has nonnegative waiting time, selects a reaction of positive propensity, and
returns its fired state. -/
theorem step_some_sound {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (hk : ∀ r, 0 ≤ k r)
    (rs : List ρ) (x : S → ℕ) (u1 u2 τ : ℝ) (r : ρ) (x' : S → ℕ)
    (h1 : 0 < u1) (hu1 : u1 ≤ 1)
    (hstep : step N k rs x u1 u2 = some (τ, r, x')) :
    0 ≤ τ ∧ 0 < N.propensity k r x ∧ x' = N.fire r x := by
  rw [step_eq] at hstep
  split_ifs at hstep
  cases hsel : selectAux N k rs x (u2 * totalPropensity N k rs x) with
  | none => simp [hsel] at hstep
  | some r' =>
    simp only [hsel, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl, rfl⟩ := hstep
    have hlog := Real.log_nonneg (one_le_one_div h1 hu1)
    exact ⟨div_nonneg hlog (totalPropensity_nonneg N k hk rs x),
      selectAux_some_pos N k rs x _ _ hsel, rfl⟩

/-- For `0 < u2 ≤ 1`, a positive total always gives a step: some
waiting time, reaction and fired state. -/
theorem step_some_of_pos {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (rs : List ρ) (x : S → ℕ) (u1 u2 : ℝ)
    (h2a : 0 < u2) (h2b : u2 ≤ 1)
    (ha0 : 0 < totalPropensity N k rs x) :
    ∃ τ r, step N k rs x u1 u2 = some (τ, r, N.fire r x) := by
  obtain ⟨r, hsel⟩ := selectAux_some_of_le_total N k rs x _
    (mul_pos h2a ha0) (mul_le_of_le_one_left ha0.le h2b)
  rw [step_eq, ite_eq_right ha0.ne', hsel]
  exact ⟨_, r, rfl⟩

/-- For nonnegative rates and `0 < u2 ≤ 1`, `step` is `none` exactly
when every listed reaction has zero propensity, a state absorbing for the
listed reactions. -/
theorem step_eq_none_iff {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (hk : ∀ r, 0 ≤ k r)
    (rs : List ρ) (x : S → ℕ) (u1 u2 : ℝ) (h2a : 0 < u2) (h2b : u2 ≤ 1) :
    step N k rs x u1 u2 = none ↔ ∀ r ∈ rs, N.propensity k r x = 0 := by
  rw [← totalPropensity_eq_zero_iff N k hk rs x]
  constructor
  · intro h
    rcases (totalPropensity_nonneg N k hk rs x).eq_or_lt with hzero | hpos
    · exact hzero.symm
    · obtain ⟨τ, r, hstep⟩ := step_some_of_pos N k rs x u1 u2 h2a h2b hpos
      simp [h] at hstep
  · intro h
    rw [step_eq, ite_eq_left h]

/-- Absorbing: the empty reaction list never fires. -/
theorem step_none_of_empty {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (x : S → ℕ) (u1 u2 : ℝ) :
    step N k ([] : List ρ) x u1 u2 = none := by
  rw [step_eq]
  simp [totalPropensity]

end Cslib.Bioinformatics.CRN

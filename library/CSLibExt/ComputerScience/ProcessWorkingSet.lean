/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.ProcessWorkingSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The working set of a process

`workingSet_specification` states that `workingSet refs t τ` is the set of pages referenced
during `(t - τ, t]`, that `workingSetSize` is its extended count (agreeing with `ncard` when
the working set is finite), that under the policy hypothesis a page with latest reference `s`
is resident exactly while `t - s < τ` (hence absent once its age reaches `τ`), and that under
`τ₁ ≤ t` a window of width `τ₁ + τ₂` is the union of the windows `(t - τ₁, t]` and
`((t - τ₁) - τ₂, t - τ₁]`. The first two conjuncts hold by definition; the third follows
from `Set.Finite.cast_ncard_eq`; the recency and expiration conjuncts rewrite with the policy
and apply the latest-reference characterization; the decomposition splits each witness time
against the dividing instant.

Source: P. J. Denning, "The working set model for program behavior", Communications of the ACM
11(5) (1968), Section 3, Figure 2 and equation (1). Denning uses `(t - τ, t)`; the half-open
window here includes the right endpoint and excludes the left, making adjacent-window unions
exact. The decomposition requires its dividing process time to be nonnegative.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.Paging

open scoped NNReal

/-- **The working set of a process.** At nonnegative process time `t` and parameter `τ`,
`workingSet refs t τ` consists of the distinct pages referenced during `(t - τ, t]`.
`workingSetSize` counts those pages, using an extended natural number that agrees with the
ordinary count for finite working sets and is infinity otherwise. The left endpoint uses real
subtraction, so a reference at time zero is included when `τ > t`.

The ideal policy `policy` keeps exactly the working set resident at every instant. A page
with latest reference time `s ≤ t` is resident exactly while its age is less than `τ`, and
leaves memory at age `τ` unless referenced again. The latest-reference hypothesis is needed
only for these recency and expiration characterizations, not for the working-set definition.

Source: P. J. Denning, "The working set model for program behavior", Communications of the ACM
11(5) (1968), Section 3, Figure 2 and equation (1). Denning uses `(t - τ, t)`; the half-open
window here includes the right endpoint and excludes the left, making adjacent-window unions
exact. The decomposition requires its dividing process time to be nonnegative. -/
public theorem workingSet_specification {Page : Type*} (refs : ℝ≥0 → Set Page)
    (resident : ℝ≥0 → ℝ≥0 → Set Page)
    (policy : ∀ t τ : ℝ≥0, resident t τ = workingSet refs t τ) :
    (∀ (t τ : ℝ≥0) (p : Page),
      p ∈ workingSet refs t τ ↔
        ∃ s : ℝ≥0, (s : ℝ) ∈ Set.Ioc ((t : ℝ) - (τ : ℝ)) (t : ℝ) ∧ p ∈ refs s) ∧
    (∀ t τ : ℝ≥0, workingSetSize refs t τ = (workingSet refs t τ).encard) ∧
    (∀ t τ : ℝ≥0, (workingSet refs t τ).Finite →
      workingSetSize refs t τ = ((workingSet refs t τ).ncard : ℕ∞)) ∧
    (∀ (p : Page) (s t τ : ℝ≥0),
      IsGreatest {u : ℝ≥0 | u ≤ t ∧ p ∈ refs u} s →
        (p ∈ resident t τ ↔ t - s < τ)) ∧
    (∀ (p : Page) (s τ : ℝ≥0),
      IsGreatest {u : ℝ≥0 | u ≤ s + τ ∧ p ∈ refs u} s →
        p ∉ resident (s + τ) τ) ∧
    (∀ (t τ₁ τ₂ : ℝ≥0), τ₁ ≤ t →
      workingSet refs t (τ₁ + τ₂) =
        workingSet refs t τ₁ ∪ workingSet refs (t - τ₁) τ₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t τ p
    rfl
  · intro t τ
    rfl
  · intro t τ hfin
    exact hfin.cast_ncard_eq.symm
  · intro p s t τ hlast
    rw [policy]
    exact mem_workingSet_iff_of_isGreatest hlast
  · intro p s τ hlast
    rw [policy, mem_workingSet_iff_of_isGreatest hlast, add_tsub_cancel_left]
    exact lt_irrefl τ
  · intro t τ₁ τ₂ hle
    ext p
    simp only [workingSet, Set.mem_union]
    have hadd : ((τ₁ + τ₂ : ℝ≥0) : ℝ) = (τ₁ : ℝ) + (τ₂ : ℝ) := NNReal.coe_add _ _
    have hsub : ((t - τ₁ : ℝ≥0) : ℝ) = (t : ℝ) - (τ₁ : ℝ) := NNReal.coe_sub hle
    have hτ₁ : (0 : ℝ) ≤ (τ₁ : ℝ) := by positivity
    have hτ₂ : (0 : ℝ) ≤ (τ₂ : ℝ) := by positivity
    rw [hadd, hsub]
    constructor
    · rintro ⟨s, hs, hps⟩
      rw [Set.mem_Ioc] at hs
      by_cases h : (s : ℝ) ≤ (t : ℝ) - (τ₁ : ℝ)
      · right
        exact ⟨s, Set.mem_Ioc.mpr ⟨by linarith [hs.1], h⟩, hps⟩
      · left
        exact ⟨s, Set.mem_Ioc.mpr ⟨lt_of_not_ge h, hs.2⟩, hps⟩
    · rintro (⟨s, hs, hps⟩ | ⟨s, hs, hps⟩)
      · rw [Set.mem_Ioc] at hs
        exact ⟨s, Set.mem_Ioc.mpr ⟨by linarith [hs.1, hτ₂], hs.2⟩, hps⟩
      · rw [Set.mem_Ioc] at hs
        exact ⟨s, Set.mem_Ioc.mpr ⟨by linarith [hs.1], by linarith [hs.2, hτ₁]⟩, hps⟩

end Cslib.Algorithms.Lean.Online.Paging

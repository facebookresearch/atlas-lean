/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Multiple self-financing community premiums on a fixed public roster -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CommunityPremiumBands
open Finset

/-- **Subscribers at a community premium.** All members in a nonempty proposed pool pay
its mean public expected claim minus a common subsidy. Customers buy exactly when their
willingness to pay is at least that net premium, including equality. A pool is stable if
these decisions reproduce the very roster used to quote its price. Each customer has
unit mass. A negative subsidy is a surcharge; the net premium need not be positive.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares choices at
a fixed profile. The public premium and participation consistency rule are defined here. -/
def Stable {I : Type*} (w cost : I → ℝ) (S : Finset I) (s : ℝ) :=
  S.Nonempty ∧ ∀ i, i ∈ S ↔ (∑ k ∈ S, cost k) / (S.card : ℝ) - s ≤ w i

/-- **Subsidies supporting adjacent insurance pools.** Consider a nonempty subscriber
set with lowest willingness $a$. The next customer $j$ is outside with willingness $b$;
among those remaining outside after adding $j$, the largest willingness is $c$, where
$a>b>c$. Let $m$ be the old pool mean and $d=(\mathrm{cost}_j-m)/(|S|+1)$. The subsidy
intervals are $[m-a,m-b)$ before and $[m+d-b,m+d-c)$ after adding this customer. A single
subsidy supports both exactly when $c-a<d<0$. In particular the added customer's claim
must be below the old mean, but not so far below that the upper end of the new interval
passes the lower end of the old one. At an upper endpoint an outsider joins.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
deviations. The adjacent-pool subsidy intervals and overlap conditions are proved here. -/
theorem bands {I : Type*} [DecidableEq I] (w cost : I → ℝ) (S : Finset I) (i j h : I)
    (inside : i ∈ S) (out : j ∉ S) (last : h ∉ insert j S)
    (low : ∀ k ∈ S, w i ≤ w k) (high : ∀ k ∉ insert j S, w k ≤ w h)
    (ordered : w h < w j) (sep : w j < w i) :
    let m := (∑ k ∈ S, cost k) / (S.card : ℝ); let d := (cost j - m) / (S.card + 1 : ℝ)
    (∀ s, Stable w cost S s ↔ s ∈ Set.Ico (m - w i) (m - w j)) ∧
      (∀ s, Stable w cost (insert j S) s ↔ s ∈ Set.Ico (m + d - w j) (m + d - w h)) ∧
      ((∃ s, Stable w cost S s ∧ Stable w cost (insert j S) s) ↔ w h - w i < d ∧ d < 0) := by
  intro m d
  have sc : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨i, inside⟩
  have avg : (∑ k ∈ insert j S, cost k) / ((insert j S).card : ℝ)=m + d := by
    rw [sum_insert out, card_insert_of_notMem out]; push_cast; dsimp [m, d]
    field_simp [sc.ne', show (S.card : ℝ) + 1 ≠ 0 by positivity]; ring
  have interval (T : Finset I) (a b : I) (ai : a ∈ T) (bo : b ∉ T)
      (mi : ∀ k ∈ T, w a ≤ w k) (mx : ∀ k ∉ T, w k ≤ w b) s :
      Stable w cost T s ↔ s ∈ Set.Ico ((∑ k ∈ T, cost k) / T.card - w a)
        ((∑ k ∈ T, cost k) / T.card - w b) := by
    constructor
    · rintro ⟨_, v⟩; have aok := (v a).1 ai; have bad := mt (v b).2 bo
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ll, uu⟩; refine ⟨⟨a, ai⟩, fun k => ⟨fun hk => by linarith [mi k hk], ?_⟩⟩
      intro v; by_contra no; linarith [mx k no]
  have A s := interval S i j inside out low (fun k nk => by
    by_cases e : k=j
    · simp [e]
    · exact (high k (by simp [e, nk])).trans ordered.le) s
  have B s := interval (insert j S) j h (mem_insert_self ..) last (fun k hk => by
    rcases mem_insert.mp hk with rfl|hk
    · exact le_rfl
    · exact sep.le.trans (low _ hk)) high s
  simp_rw [avg] at B; refine ⟨A, B, ?_⟩; simp_rw [A, B]; constructor
  · rintro ⟨s,⟨x, y⟩, z, t⟩; constructor <;> linarith
  · rintro ⟨x, y⟩
    refine ⟨max (m - w i) (m + d - w j),⟨le_max_left .., ?_⟩, le_max_right .., ?_⟩ <;>
      apply max_lt <;> linarith

end MathlibExt.GameTheory.CommunityPremiumBands

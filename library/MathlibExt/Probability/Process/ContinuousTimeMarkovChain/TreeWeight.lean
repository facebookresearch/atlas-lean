/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Spanning in-tree weights of a rate matrix

Each non-root state contributes the weight of its edge to its parent. In an irreducible
chain there is a positive-weight tree at every root.
-/

namespace MathlibExt.Biology.Dynamics.SystemsBiology

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] public section

/-- `t : ι → ι` is a spanning in-tree rooted at `r` (each `i ≠ r` points to its parent
`t i`): `t r = r` and iterating `t` from any state reaches `r`. -/
def IsInTree (r : ι) (t : ι → ι) : Prop :=
  t r = r ∧ ∀ i, ∃ k, t^[k] i = r

/-- The total weight `∑_t ∏_{i ≠ r} Q i (t i)` of the spanning in-trees rooted at `r`. -/
noncomputable def treeWeight (Q : Matrix ι ι ℝ) (r : ι) : ℝ := by
  classical
  exact ∑ t ∈ univ.filter (IsInTree r), ∏ i ∈ univ.erase r, Q i (t i)

/-- A rate matrix is irreducible if every state reaches every other state through positive
jump rates. -/
def IsIrreducible (Q : Matrix ι ι ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i j

end

-- `i` reaches `r` in at most `n` positive-rate jumps.
private def ReachWithin (Q : Matrix ι ι ℝ) (r : ι) : ℕ → ι → Prop
  | 0, i => i = r
  | n + 1, i => i = r ∨ ∃ b, (i ≠ b ∧ 0 < Q i b) ∧ ReachWithin Q r n b

omit [Fintype ι] [DecidableEq ι] in
-- Reachability gives a finite number of steps.
private theorem exists_reachWithin {Q : Matrix ι ι ℝ} {r i : ι}
    (h : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i r) :
    ∃ n, ReachWithin Q r n i := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Or.inr ⟨_, hab, hn⟩⟩

omit [Fintype ι] [DecidableEq ι] in
-- A spanning in-tree never maps a non-root state to itself.
private theorem isInTree_ne {r : ι} {t : ι → ι} (ht : IsInTree r t) {i : ι} (hi : i ≠ r) :
    t i ≠ i := by
  intro hti
  obtain ⟨k, hk⟩ := ht.2 i
  rw [Function.iterate_fixed hti] at hk
  exact hi hk

/-- For an irreducible rate matrix every in-tree weight is positive. -/
public theorem treeWeight_pos {Q : Matrix ι ι ℝ} (hQ : ProbabilityTheory.IsRateMatrix Q)
    (hirr : IsIrreducible Q) (r : ι) : 0 < treeWeight Q r := by
  classical
  have hex : ∀ i, ∃ n, ReachWithin Q r n i := fun i => exists_reachWithin (hirr i r)
  let d : ι → ℕ := fun i => Nat.find (hex i)
  have hstep : ∀ i, i ≠ r → ∃ b, (i ≠ b ∧ 0 < Q i b) ∧ d b < d i := by
    intro i hi
    have hspec := Nat.find_spec (hex i)
    rcases hdi : Nat.find (hex i) with _ | n
    · rw [hdi] at hspec; exact absurd hspec hi
    · rw [hdi] at hspec
      rcases hspec with h | ⟨b, hb, hbn⟩
      · exact absurd h hi
      · exact ⟨b, hb, lt_of_le_of_lt (Nat.find_min' (hex b) hbn) (by simp [d, hdi])⟩
  let t₀ : ι → ι := fun i => if hi : i = r then r else Classical.choose (hstep i hi)
  have ht₀ : ∀ i, i ≠ r → (i ≠ t₀ i ∧ 0 < Q i (t₀ i)) ∧ d (t₀ i) < d i := by
    intro i hi
    simp only [t₀, hi, ↓reduceDIte]
    exact Classical.choose_spec (hstep i hi)
  have htree : IsInTree r t₀ := by
    refine ⟨by simp [t₀], fun i => ?_⟩
    induction hd : d i using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      by_cases hi : i = r
      · exact ⟨0, hi⟩
      · obtain ⟨k, hk⟩ := ih _ (hd ▸ (ht₀ i hi).2) (t₀ i) rfl
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  have hnonneg : ∀ t ∈ univ.filter (IsInTree r), 0 ≤ ∏ a ∈ univ.erase r, Q a (t a) := by
    intro t ht
    refine Finset.prod_nonneg fun a ha => hQ.nonneg_of_ne ?_
    exact (isInTree_ne (Finset.mem_filter.1 ht).2 (Finset.ne_of_mem_erase ha)).symm
  simp only [treeWeight]
  refine Finset.sum_pos' (fun t ht => ?_) ⟨t₀, by simp [htree], ?_⟩
  · convert hnonneg t (by simpa using ht)
  · exact Finset.prod_pos fun a ha => (ht₀ a (Finset.ne_of_mem_erase ha)).1.2

end MathlibExt.Biology.Dynamics.SystemsBiology

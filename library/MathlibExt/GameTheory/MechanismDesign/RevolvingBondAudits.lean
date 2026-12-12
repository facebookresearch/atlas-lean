/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Optimal audit dates for a replenished performance bond -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RevolvingBondAudits
open Finset

/-- **Reachability in exactly $k$ inspections.** Start at date zero and make successive
audits at nondecreasing dates up to the final date $n$. For the bond predicate used below,
an interval is admissible only if every subset of deviations in it yields at most the
discounted bond forfeited at its end. Each audit settles the preceding interval and resets
the bond for the next one. Padding by equal dates requires `safe a a`, as holds for the
nonnegative bond below.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, treats repeated payoffs under
discounting. The audit reachability relation is defined here. -/
inductive Reach (n : ℕ) (safe : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | start : Reach n safe 0 0
  | audit {k a} (pre : Reach n safe k a) (b : ℕ) (ord : a ≤ b) (last : b ≤ n)
      (ok : safe a b) : Reach n safe (k + 1) b

/-- **Furthest protected horizon with a fixed bond.** Write $g_i$ for the discounted gain
from deviating on date $i$ and $D_b≥0$ for the present value of the fixed bond at audit
date $b$. Deviations add, but any nonempty set in one interval forfeits only one bond.
The interval $[a,b)$ deters every such set exactly when the sum of its positive gains is
at most $D_b$. Move each audit as far forward as that test permits, up to the deadline.
After $k$ moves this rule attains the greatest date protectable with $k$ audits. A shorter
schedule counts by padding with zero-length intervals. The result permits arbitrary
nonnegative date-dependent bond values without assuming they decrease over time.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, discounts repeated returns.
The bond audit test and the sharp horizon with limited inspections are proved here. -/
theorem horizon (n : ℕ) (g D : ℕ → ℝ) (collateral : ∀ b, 0 ≤ D b) :
    let safe := fun a b : ℕ => ∀ S ⊆ Ico a b, (∑ i ∈ S, g i) ≤ D b
    let gain := fun a b : ℕ => ∑ i ∈ Ico a b, max 0 (g i)
    let dates := fun a => (Icc a n).filter fun b => gain a b ≤ D b
    let next := fun a => (insert a (dates a)).max' (insert_nonempty ..)
    (∀ a b, safe a b ↔ gain a b ≤ D b) ∧
      ∀ k, IsGreatest {b | Reach n safe k b} (next^[k] 0) := by
  classical
  intro safe gain dates advance
  have iffSafe a b : safe a b ↔ gain a b ≤ D b := by
    constructor
    · intro h
      let T := (Ico a b).filter fun i => 0 < g i
      have v := h T (filter_subset ..)
      have eq : gain a b=∑ i ∈ T, g i := by
        dsimp [gain, T]; rw [sum_filter]; apply sum_congr rfl; intro i _
        split_ifs with z <;> simp [max_def] <;> grind
      rwa [eq]
    · intro h S sub; exact (sum_le_sum (fun i (_ : i ∈ S) => le_max_right (0 : ℝ) (g i))).trans
        ((sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => le_max_left ..)).trans h)
  have mem a (ha : a ≤ n) : advance a ∈ dates a := by
    have m := max'_mem (insert a (dates a)) (insert_nonempty ..)
    rcases mem_insert.mp m with e|m
    · change (insert a (dates a)).max' _ ∈ dates a; rw [e]; apply mem_filter.mpr
      exact ⟨mem_Icc.mpr ⟨le_rfl, ha⟩, by simpa [gain] using collateral a⟩
    · exact m
  have bound k b (h : Reach n safe k b) : b ≤ n := by cases h <;> omega
  refine ⟨iffSafe, ?_⟩; intro k; induction k with
  | zero => refine ⟨.start, ?_⟩; rintro b (h : Reach n safe 0 b); cases h; rfl
  | succ k ih =>
    let a := advance^[k] 0
    have atA : Reach n safe k a := ih.1
    obtain ⟨limits, canPay⟩ := mem_filter.mp (mem a (bound k a atA))
    obtain ⟨lower, upper⟩ := mem_Icc.mp limits
    rw [Function.iterate_succ_apply']
    refine ⟨.audit atA _ lower upper ((iffSafe ..).2 canPay), ?_⟩
    rintro b (p : Reach n safe (k + 1) b); cases p with
    | @audit _ s path b sb bn ok =>
      have sa : s ≤ a := ih.2 path
      rcases le_total b a with ba|ab
      · exact ba.trans lower
      · apply le_max'; apply mem_insert_of_mem; apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨ab, bn⟩, (iffSafe a b).1 ?_⟩
        intro S sub; exact ok S (sub.trans (fun i hi => mem_Ico.mpr
          ⟨sa.trans (mem_Ico.mp hi).1, (mem_Ico.mp hi).2⟩))

end MathlibExt.GameTheory.RevolvingBondAudits

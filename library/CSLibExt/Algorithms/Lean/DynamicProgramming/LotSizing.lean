/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Table

/-!
# Optimal lots, purchases and end-of-period stocks

Compute an attained minimum on the given chronological rows. The interval recurrence
alone would optimize only over a restricted class of policies. The exchange theorem
is what makes its lower bound valid for arbitrary feasible nonnegative order quantities
with zero initial and terminal stock. Equal-cost alternatives need not use the same dates.
-/

public section
namespace Cslib.Algorithms.Lean.LotSizing
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Optimal score and segmentation for the supplied horizon.** The segmentation
stores the last lot first; `solve` returns chronological quantities and inventories.

Source: the ATLAS Wagner–Whitin prefix recursion and the proved exchange theorem. -/
@[expose] def record (ps : List (Period K)) := (table ps ps.length).getD ps.length (0,[])

/-- **Compute a bill and one chronological action per period.** The minimum-cost guarantee
requires nonnegative demand, setup and holding costs in each row. This function does not
validate those inputs; use `checked` for the first invalid row.
An action is `(order quantity, end inventory)`. The horizon may be empty, prices may
vary by period and a zero-quantity order pays no setup.

Source: ATLAS economics roadmap, *The Wagner–Whitin dynamic lot-sizing recursion*;
exact interval optimization and reconstruction proved here. -/
@[expose] def solve (ps : List (Period K)) : K × List (K × K) :=
  let r := record ps; (r.1,actions r.2 0)

-- The lower bound allows competing plans to order with positive inventory; it assumes no block
-- structure.
/-- **Global attainment and optimality against every physical order plan.** If every period of `ps`
satisfies `Good` (nonnegative demand, setup and holding rate), then the actions of `solve ps` form a
run that starts and ends with zero stock, costs `(solve ps).1`, and orders positively only on
entering with zero stock; and every run on `ps` that starts and ends with zero stock costs at least
`(solve ps).1`.

Source: exchange normalization for arbitrary feasible plans and prefix-table optimality. -/
theorem solve_spec (ps : List (Period K)) (ok : ∀ p ∈ ps, Good p) :
    Run true 0 ps (solve ps).2 0 (solve ps).1 ∧
      ∀ qs C, Run false 0 ps qs 0 C → (solve ps).1 ≤ C := by
  have best : Best ps (record ps) := by
    simpa [record] using table_best ps ps.length ps.length le_rfl le_rfl
  have good := fun x (m : x ∈ horizon (record ps).2) => ok x (best.1 ▸ m)
  have run := blocks_run (record ps).2 good; rw [best.1,best.2.1] at run
  refine ⟨run,?_⟩; intro qs C h; obtain ⟨bs,cover,_,le⟩ := normalize h ok
  exact (best.2.2 bs cover).trans le

-- This is an existence statement, not a requirement on every optimum when marginal prices tie.
/-- **Some globally optimal feasible plan satisfies zero-inventory ordering.** If every period of
`ps` satisfies `Good` (nonnegative demand, setup and holding rate), some plan that starts and ends
with zero stock and orders only when its entering stock is zero costs no more than every plan that
starts and ends with zero stock.

Source: the zero-inventory ordering statement on the ATLAS dynamic lot-sizing roadmap. -/
theorem exists_zero_inventory_optimum (ps : List (Period K)) (ok : ∀ p ∈ ps, Good p) :
    ∃ qs C, Run true 0 ps qs 0 C ∧ ∀ us D, Run false 0 ps us 0 D → C ≤ D :=
  ⟨_,_,(solve_spec ps ok).1,(solve_spec ps ok).2⟩

/-- **The attained value on a chronological prefix.** At a positive endpoint its
value is attained by some final contiguous lot and bounds every such choice.

Source: Bellman prefix cost in the Wagner–Whitin recurrence. -/
@[expose] def prefixCost (ps : List (Period K)) (j : ℕ) := (record (ps.take j)).1

-- If the final lot has no demand it pays neither setup nor procurement.
/-- **Bellman recurrence as a minimum, including an attaining final cut.** For `0 < j ≤ ps.length`,
`prefixCost ps j ≤ prefixCost ps pre.length + b.bill 0` for every split `pre ++ b.rows = ps.take j`
into a prefix and a final lot `b`, with equality for some such split. Here `b.bill 0` is the cost of
covering the lot's periods by one purchase in its first period.

Source: ATLAS roadmap's prefix minimum, derived here from the actual table. -/
theorem prefix_recursion (ps : List (Period K)) (j : ℕ) (pos : 0 < j) (bound : j ≤ ps.length) :
    (∃ pre b, pre ++ Lot.rows b = ps.take j ∧
      prefixCost ps j = prefixCost ps pre.length + b.bill 0) ∧
    ∀ pre b, pre ++ Lot.rows b = ps.take j →
      prefixCost ps j ≤ prefixCost ps pre.length + b.bill 0 := by
  have best (s : List (Period K)) : Best s (record s) := by
    simpa [record] using table_best s s.length s.length le_rfl le_rfl
  let s := ps.take j
  have same {pre : List (Period K)} {b : Lot K} (cut : pre++b.rows = s) :
      ps.take pre.length = pre := by
    have length := congrArg List.length cut
    change _ = (ps.take j).length at length
    simp only [List.length_append,List.length_take,Nat.min_eq_left bound] at length
    have e := congrArg (List.take pre.length) cut
    have small : pre.length ≤ j := by omega
    simpa [s,List.take_append,List.take_take,Nat.min_eq_left small] using e.symm
  have lower (pre : List (Period K)) (b : Lot K) (cut : pre++b.rows = s) :
      prefixCost ps j ≤ prefixCost ps pre.length + b.bill 0 := by
    have e := same cut; have prev := best pre
    have cover : horizon (b::(record pre).2) = s := by rw [horizon,prev.1,cut]
    have lo := (best s).2.2 _ cover; simpa only [prefixCost,e,value,prev.2.1] using lo
  refine ⟨?_,lower⟩; cases eq : (record s).2 with
  | nil => have empty := (best s).1; rw [eq] at empty; have := congrArg List.length empty
           simp [s,horizon,Nat.min_eq_left bound] at this; omega
  | cons b bs =>
    have cover := (best s).1; have score := (best s).2.1; rw [eq] at cover score
    refine ⟨horizon bs,b,cover,le_antisymm (lower _ _ cover) ?_⟩
    have price := (best (horizon bs)).2.2 bs rfl
    change prefixCost ps (horizon bs).length + b.bill 0 ≤ (record s).1
    rw [prefixCost,same cover,← score,value]; exact add_le_add_left price _

end Cslib.Algorithms.Lean.LotSizing

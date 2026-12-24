/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Normalize
public import Mathlib.Data.List.MinMax

/-!
# Prefix dynamic programming for Wagner–Whitin lots

For each positive prefix try every possible start of its last lot. Add the actual
cost of that lot to the previously stored optimum for all earlier periods. A retained
last-lot-first list is a chronological partition witness read from the end backward;
`actions` turns it into chronological orders and end inventories.
-/

public section
namespace Cslib.Algorithms.Lean.LotSizing
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Nonempty suffix lots paired with their preceding prefix.** For a horizon of
length `j` there are `j` such choices, including a singleton or the whole prefix.

Source: possible last orders in the Wagner–Whitin recurrence. -/
@[expose] def cuts : List (Period K) → List (List (Period K) × Lot K)
  | [] => []
  | p::ps => ([],⟨p,ps⟩)::(cuts ps).map (fun (before,b) => (p::before,b))

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The trial list has one row per possible last-lot start.** This is a count of
candidate intervals, not a running-time bound for the list and field operations.

Source: one cut before each original period. -/
theorem cuts_length (ps : List (Period K)) : (cuts ps).length = ps.length := by
  induction ps <;> simp [cuts, *]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Every exact last-lot decomposition appears, and only genuine intervals appear.**

Source: cut recursion on the original period list. -/
theorem mem_cuts (ps pre : List (Period K)) (b : Lot K) : (pre,b) ∈ cuts ps ↔ pre++b.rows = ps := by
  induction ps generalizing pre with
  | nil => simp [cuts,Lot.rows]
  | cons p ps ih =>
    cases pre with
    | nil => cases b; simp [cuts,Lot.rows]
    | cons a pre => simp [cuts,ih,Lot.rows,List.cons.injEq]; grind

/-- **Score and attained segmentation for one prefix.**

Source: state of the original-period prefix dynamic program. -/
abbrev Row (K : Type*) := K × List (Lot K)

/-- **Exact minimum among chronological segmentations**, before using exchange to
compare against arbitrary physical orders and stocks.

Source: Bellman prefix invariant proved here. -/
@[expose] def Best (ps : List (Period K)) (r : Row K) :=
  horizon r.2 = ps ∧ value r.2 0 = r.1 ∧ ∀ bs, horizon bs = ps → r.1 ≤ value bs 0

/-- **Append a candidate last lot to the optimum record for its preceding periods.**
A zero-demand lot is allowed and incurs no setup at zero terminal stock.

Source: `cost(i,j)` plus the optimum up to `i-1`. -/
@[expose] def trial (prev : ℕ → Row K) (c : List (Period K) × Lot K) : Row K :=
  let r := prev c.1.length; (r.1+c.2.bill 0,c.2::r.2)

/-- **Least of all genuine last-lot choices** with one attaining witness retained.

Source: the prefix minimum in the ATLAS Wagner–Whitin recursion. -/
def update (ps : List (Period K)) (prev : ℕ → Row K) :=
  (((cuts ps).map (trial prev)).minOn? Prod.fst).getD (0,[])

private theorem update_best {ps : List (Period K)} (ne : ps ≠ []) (prev : ℕ → Row K)
    (ih : ∀ pre b, pre ++ Lot.rows b = ps → Best pre (prev pre.length)) :
    Best ps (update ps prev) := by
  let opts := (cuts ps).map (trial prev)
  have pos : opts ≠ [] := by
    intro e; have eq := congrArg List.length e; simp [opts,cuts_length] at eq; contradiction
  let win := opts.minOn Prod.fst pos
  have eq : update ps prev = win := by
    change (opts.minOn? _).getD _ = _; rw [List.minOn?_eq_some_minOn pos]; rfl
  rw [eq]; have member : win ∈ opts := List.minOn_mem
  obtain ⟨⟨pre,b⟩,m,chosen⟩ := List.mem_map.mp (show win ∈ opts from member)
  have cover := (mem_cuts ..).mp m; obtain ⟨base,price,_⟩ := ih pre b cover
  rw [← chosen]; refine ⟨by change horizon (prev pre.length).2 ++ b.rows = ps; rwa [base],?_,?_⟩
  · change value (prev pre.length).2 0 + b.bill 0 = _; rw [price]; rfl
  · intro bs h; cases bs with
    | nil => exact (ne h.symm).elim
    | cons z zs =>
      have candidate := (mem_cuts ..).mpr h
      have mx := List.mem_map_of_mem (f := trial prev) candidate
      have least : win.1 ≤ (trial prev (horizon zs,z)).1 :=
        List.apply_minOn_le_of_mem (f := Prod.fst) mx
      rw [chosen]; exact least.trans (add_le_add_left ((ih (horizon zs) z h).2.2 zs rfl) _)

/-- **Table through a chosen prefix length.** The row for zero periods has zero cost
and no lots. For positive `j` only earlier table entries are read.

Source: executable Wagner–Whitin prefix dynamic program with reconstruction. -/
def table (ps : List (Period K)) : ℕ → List (Row K)
  | 0 => [(0,[])]
  | k+1 => let prev := table ps k
           prev ++ [update (ps.take (k+1)) (fun i => prev.getD i (0,[]))]

omit [IsStrictOrderedRing K] in
private theorem table_len (ps : List (Period K)) (k : ℕ) : (table ps k).length = k+1 := by
  induction k <;> simp [table, *]

/-- **For `j ≤ k ≤ ps.length`, entry `j` of `table ps k` attains its block optimum.**
A default lookup does not stand in for any out-of-range predecessor in the recurrence.

Source: induction over the materialized prefix table. -/
theorem table_best (ps : List (Period K)) (k j : ℕ) (jk : j ≤ k) (len : k ≤ ps.length) :
    Best (ps.take j) ((table ps k).getD j (0,[])) := by
  induction k generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero jk
    refine ⟨rfl,rfl,?_⟩; intro bs h; cases bs with
    | nil => exact le_rfl
    | cons b bs => simp [horizon,Lot.rows] at h
  | succ k ih =>
    rw [table,List.getD_eq_getElem?_getD]; by_cases eq : j = k+1
    · subst j; rw [List.getElem?_append_right (by simp [table_len]),table_len,Nat.sub_self]
      simp only [List.getElem?_cons_zero,Option.getD_some]
      apply update_best (by
        intro nil; have eq := congrArg List.length nil
        simp [List.length_take,Nat.min_eq_left len] at eq)
      intro pre b h; have length := congrArg List.length h
      simp only [List.length_append,Lot.rows,List.length_cons,List.length_take,
        Nat.min_eq_left len] at length
      have small : pre.length ≤ k := by omega
      have e := congrArg (List.take pre.length) h
      have bound : pre.length ≤ k+1 := by omega
      have same : pre = ps.take pre.length := by
        simpa [List.take_append,List.take_take,Nat.min_eq_left bound] using e
      have recBest := ih _ small (by omega); rw [← same] at recBest; exact recBest
    · rw [List.getElem?_append_left (by rw [table_len]; omega)]
      exact ih _ (by omega) (by omega)

end Cslib.Algorithms.Lean.LotSizing

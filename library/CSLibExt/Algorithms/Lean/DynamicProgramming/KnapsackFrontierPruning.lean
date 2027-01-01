/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Sound dominance pruning after every knapsack item -/

@[expose] public section
namespace KnapsackPareto

/-- **One outcome dominates another when it costs no more and returns at least as much.**
Pairs store total weight first and total value second. Equality counts as domination;
keeping both copies is unnecessary for feasibility, though not for counting witnesses.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.1, Knapsack problem definition, pp. 215–216,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These two coordinates
correspond to the simultaneous knapsack thresholds. -/
def Dom (x y : Nat × Nat) := x.1≤y.1 ∧ y.2≤x.2
private instance instDecidableDom (x y : Nat × Nat) : Decidable (Dom x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Remove outcomes made unnecessary by another outcome.**
If a retained point covers the candidate, drop it. Otherwise keep the candidate and
remove exactly the retained points it covers. This procedure chooses one copy of tied pairs.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.1, Knapsack problem definition, pp. 215–216,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This local pruning
operation is derived for the decision variant. -/
@[no_expose] def prune : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | a::s => let t := prune s
            if t.any (fun b => decide (Dom b a)) then t
            else a::t.filter (fun b => decide (¬Dom a b))

/-- **Add the next item to every take branch and retain the skip branches.**
No capacity cutoff is applied here, so the resulting candidate list can answer different
capacity and value queries on the same inputs.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.1, Knapsack problem definition, pp. 215–216,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This implements the
optional selection of each item. -/
def branch (a : Nat × Nat) (s : List (Nat × Nat)) :=
  s++s.map (fun b => (b.1+a.1,b.2+a.2))

/-- **Build the pruned Pareto frontier without preserving witness multiplicities.**
After each skip/take expansion keep only useful weight-value pairs. The empty selection
remains a valid starting point; no polynomial bound on frontier size is assumed.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.1, Knapsack problem definition, pp. 215–216,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is a
dominance-based algorithm for the two inequalities in the text. -/
def frontier : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(0,0)] | a::s => prune (branch a (frontier s))

/-- **The pruned output preserves all capacity and value decisions simultaneously.**
Every retained point is attained by a subset and every attainable point is dominated by
one retained point. Consequently a feasible point for any upper weight/lower value query
exists in the frontier precisely when exhaustive skip/take expansion has one.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.1, Knapsack problem definition, pp. 215–216,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source defines
the decision predicate. The intermediate dominance invariant and threshold equivalence are
proved here for finite lists. -/
theorem preserves (items : List (Nat × Nat)) :
    let all := items.foldr branch [(0,0)]
    (∀ x ∈ frontier items, x ∈ all) ∧ (∀ y ∈ all, ∃ x ∈ frontier items, Dom x y) ∧
    ∀ W V : Nat, (∃ x ∈ frontier items, x.1≤W ∧ V≤x.2) ↔ ∃ y ∈ all, y.1≤W ∧ V≤y.2 := by
  have trans {a b c} (h : Dom a b) (g : Dom b c) : Dom a c := ⟨h.1.trans g.1,g.2.trans h.2⟩
  have refl (a) : Dom a a := ⟨le_rfl,le_rfl⟩
  have cut (s : List (Nat × Nat)) : (∀ a ∈ prune s, a ∈ s) ∧ ∀ a ∈ s, ∃ b ∈ prune s, Dom b a := by
    induction s with
    | nil => simp [prune]
    | cons a s ih =>
      by_cases has : ∃ b ∈ prune s, Dom b a
      · have yes : (prune s).any (fun b => decide (Dom b a))=true := by simpa using has
        rw [prune,ite_eq_left yes]; constructor
        · exact fun _ h => List.mem_cons_of_mem _ (ih.1 _ h)
        · intro y hy; rcases List.mem_cons.mp hy with rfl|mem
          · exact has
          · exact ih.2 _ mem
      · have no : (prune s).any (fun b => decide (Dom b a))=false := by simpa using has
        rw [prune,no]; simp only [Bool.false_eq_true,ite_false]; constructor
        · intro x hx; rcases List.mem_cons.mp hx with rfl|m
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih.1 _ (List.mem_filter.mp m).1)
        · intro x hx; rcases List.mem_cons.mp hx with rfl|m
          · exact ⟨_,List.mem_cons_self ..,refl _⟩
          · obtain ⟨b,hb,d⟩ := ih.2 _ m; by_cases ab : Dom a b
            · exact ⟨_,List.mem_cons_self ..,trans ab d⟩
            · exact ⟨_,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hb,by simpa using ab⟩),d⟩
  have inv (s : List (Nat × Nat)) :
      (∀ a ∈ frontier s, a ∈ s.foldr branch [(0,0)]) ∧
      ∀ a ∈ s.foldr branch [(0,0)], ∃ b ∈ frontier s, Dom b a := by
    induction s with
    | nil => simp [frontier,refl]
    | cons a s ih =>
      have cut' := cut (branch a (frontier s)); simp only [List.foldr_cons,frontier]
      constructor
      · intro x hx; have h := cut'.1 x hx; simp [branch] at h ⊢; grind
      · intro x hx; simp only [branch,List.mem_append,List.mem_map] at hx
        apply Exists.elim (show ∃ y ∈ branch a (frontier s), Dom y x by
          rcases hx with h|⟨z,h,rfl⟩
          · obtain ⟨y,hy,dy⟩ := ih.2 _ h; exact ⟨y,List.mem_append_left _ hy,dy⟩
          · obtain ⟨y,hy,dy⟩ := ih.2 _ h
            exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem hy),Nat.add_le_add_right dy.1 _,
              Nat.add_le_add_right dy.2 _⟩)
        rintro y ⟨hy,dy⟩; obtain ⟨z,hz,dz⟩ := cut'.2 _ hy; exact ⟨z,hz,trans dz dy⟩
  intro all; obtain ⟨sub,covers⟩ := inv items; refine ⟨sub,covers,?_⟩
  intro W V; constructor
  · rintro ⟨x,hx,w,v⟩; exact ⟨x,sub _ hx,w,v⟩
  · rintro ⟨y,hy,w,v⟩; obtain ⟨x,hx,h⟩ := covers _ hy; exact ⟨x,hx,h.1.trans w,v.trans h.2⟩

/-- **No two positions in the retained frontier dominate one another.**
This also prevents retaining equal pairs more than once. The completeness statement
for threshold queries does not require retaining different witnesses with equal outcomes.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.1, Knapsack problem definition, pp. 215–216,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This antichain
invariant belongs to the local pruning algorithm for the two textbook thresholds. -/
theorem antichain (items : List (Nat × Nat)) :
    (frontier items).Pairwise (fun x y => ¬Dom x y ∧ ¬Dom y x) := by
  have cut (s : List (Nat × Nat)) : (prune s).Pairwise (fun x y => ¬Dom x y ∧ ¬Dom y x) := by
    induction s with
    | nil => simp [prune]
    | cons a s ih =>
      by_cases has : ∃ b ∈ prune s, Dom b a
      · have yes : (prune s).any (fun b => decide (Dom b a))=true := by simpa using has
        simpa only [prune,ite_eq_left yes] using ih
      · have no : (prune s).any (fun b => decide (Dom b a))=false := by simpa using has
        rw [prune,no]; simp only [Bool.false_eq_true,ite_false,List.pairwise_cons]
        refine ⟨?_,ih.filter _⟩; intro y hy
        obtain ⟨m,h⟩ := List.mem_filter.mp hy
        exact ⟨by simpa using h,fun d => has ⟨y,m,d⟩⟩
  cases items with | nil => simp [frontier] | cons a s => exact cut _

end KnapsackPareto

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # First-pivot slack in ordered search with destructive answers -/

@[expose] public section
namespace BreakPivot
open Finset

/-- **A destructive comparison consumes one test and one break on its lower side.**
Candidates form a consecutive interval. With more than one candidate, a pivot must
separate two nonempty pieces. If either resource is exhausted, no comparison remains.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies decision trees. The
two-budget ordered-search game is local. Defined here. -/
def Wins : Nat → Nat → Nat → Prop
  | 0,_,n => n≤1
  | _+1,0,n => n≤1
  | t+1,k+1,n => n≤1 ∨ ∃ a,0<a ∧ a<n ∧ Wins t k a ∧ Wins t (k+1) (n-a)

/-- **The two remaining capacities give the entire interval of admissible first pivots.**
Measure a pivot by its lower piece size, in a nontrivial interval of $n$ candidates.
Start with $t+1$ comparisons and $k+1$ breakages, with fewer breakages than tests.
After a destructive answer the lower piece has one fewer breakage; the upper piece
retains the original stock. Each capacity sums binomial coefficients up to the
remaining breakage count. A saturated interval forces the pivot uniquely.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives query trees. The pivot
menu is proved here. -/
theorem menu (t k n : Nat) (limited : k < t) (many : 1 < n) :
    let cap := fun s b => ∑ j ∈ range (b+1),Nat.choose s j
    let lower := cap t k
    let upper := cap t (k+1)
    let valid := fun a => 0<a ∧ a<n ∧ Wins t k a ∧ Wins t (k+1) (n-a)
    (∀ a,valid a ↔ max 1 (n-upper)≤a ∧ a≤min (n-1) lower) ∧
      ((∃ a,valid a) ↔ n≤lower+upper) ∧
      (n=lower+upper → ∀ a,valid a ↔ a=lower) ∧ lower<upper := by
  intro cap lower upper valid
  have inc x y : cap x (y+1)=cap x y+x.choose (y+1) := sum_range_succ ..
  have one s b : 1≤cap s b := by induction b with
    | zero => simp [cap]
    | succ b ih => rw [inc]; omega
  have pas s b : cap (s+1) (b+1)=cap s b+cap s (b+1) := by
    induction b with
    | zero => simp [cap,sum_range_succ,add_comm]
    | succ b ih =>
      rw [inc (s+1),ih,Nat.choose_succ_succ,inc s (b+1),inc s b]
      simp only [Nat.succ_eq_add_one]; omega
  have fits s b v : Wins s b v ↔ v≤cap s b := by
    induction s generalizing b v with
    | zero =>
      have v0 : cap 0 b=1 := by induction b with
        | zero => simp [cap]
        | succ b ih => rw [inc,ih]; simp
      simp [Wins,v0]
    | succ s ih => cases b with
      | zero => simp [Wins,cap]
      | succ b =>
        rw [Wins,pas]; simp_rw [ih]; have h₁ := one s b; have h₂ := one s (b+1)
        constructor
        · intro h; rcases h with h|⟨a,ha,ab,lo,hi⟩ <;> omega
        · intro bound; by_cases small : v≤1; · exact Or.inl small
          exact Or.inr ⟨min (v-1) (cap s b),by omega,by omega,by omega,by omega⟩
  have l : 0<lower := one _ _; have h : 0<upper := one _ _
  have exact' a : valid a ↔ max 1 (n-upper)≤a ∧ a≤min (n-1) lower := by
    dsimp only [valid]; rw [fits,fits]; change _ ↔ max 1 (n-cap t (k+1))≤a ∧ a≤min (n-1) (cap t k)
    omega
  have diff : upper=lower+t.choose (k+1) := sum_range_succ ..
  have positive := Nat.choose_pos (show k+1≤t by omega)
  refine ⟨exact',?_,?_,by omega⟩
  · constructor
    · rintro ⟨a,ha⟩; have v := (exact' a).1 ha; omega
    · intro bound; exact ⟨min (n-1) lower,(exact' _).2 ⟨by omega,by omega⟩⟩
  · intro full a; rw [exact']; omega

end BreakPivot

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Completing circular priority witness incidences

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, pp. 29–30. Vadhan credits a satisfying input to a first satisfied
clause. This circular next-witness gap observation and root completion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CyclicWitnessGapRootCompletion
open Finset

/-- **Directed consecutive-witness masses at an increasing pair of labels.** Labels
are $0$ through $n$ in circular order. A pure pair $i < j$ contributes once in each
direction. For a triple, $i$ goes immediately to $j$ when its third label is
outside their open interval; $j$ goes immediately to $i$ when the third label is
inside. Read only increasing indices of the pair and triple mass arrays. The
possible contribution of the root label zero is shown separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, pp. 29–30. Vadhan credits an input to its earliest satisfied
clause. These two consecutive-witness incidence totals in a circular order are defined here. -/
def gaps (n : ℕ) (p : ℕ → ℕ → ℝ) (t : ℕ → ℕ → ℕ → ℝ) (i j : ℕ) :=
  (p i j+(if 0 < i then t 0 i j else 0)+∑ k∈range n,
    if k+1 < i then t (k+1) i j else if j < k+1 then t i j (k+1) else 0,
   p i j+∑ k∈range n,if i < k+1 ∧ k+1<j then t i (k+1) j else 0)

/-- **Fixing the triples avoiding one root completes the entire circular gap table.**
Two models have the same masses for triples whose least label is positive.
Then their directed gap tables coincide if and only if all increasing pair and
triple entries agree. On four labels two different unit-mass laws can share the
entire directed table: an individual unrooted triple, two rooted entries and the
pure pair contributions cannot in general be separated from that table alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, pp. 29–30. Vadhan assigns one witness from an ordered list. The
root completion and four-label trade for cyclic next-witness records are derived here. -/
theorem complete (n : ℕ) (p P : ℕ → ℕ → ℝ) (t T : ℕ → ℕ → ℕ → ℝ)
    (given : ∀ i j k, 0 < i → i < j → j < k → k ≤ n → t i j k = T i j k) :
    ((∀ i j,i < j → j ≤ n → gaps n p t i j=gaps n P T i j) ↔
      (∀ i j,i < j → j ≤ n → p i j=P i j) ∧ ∀ i j k,i < j → j < k → k ≤ n → t i j k=T i j k) ∧
      (let a := fun i j : ℕ ↦ if (i,j)=(0,2) then (1/3:ℝ) else 0
       let b := fun i j : ℕ ↦ if (i,j)=(1,3) then (1/3:ℝ) else 0
       let u := fun i j k : ℕ ↦ if (i,j,k)=(1,2,3) ∨ (i,j,k)=(0,1,3) then (1/3:ℝ) else 0
       let v := fun i j k : ℕ ↦ if (i,j,k)=(0,2,3) ∨ (i,j,k)=(0,1,2) then (1/3:ℝ) else 0
       u 1 2 3≠v 1 2 3 ∧ a 0 2≠b 0 2 ∧ ∀ i j,i < j → j ≤ 3 → gaps 3 a u i j=gaps 3 b v i j) := by
  classical
  have inside (i j : ℕ) (known : ∀ k,i < k → k < j → t i k j=T i k j) :
      (∑ k∈range n,if i < k+1 ∧ k+1<j then t i (k+1) j else 0)=
        ∑ k∈range n,if i < k+1 ∧ k+1<j then T i (k+1) j else 0 := by
    apply sum_congr rfl; intro k _; split_ifs with h
    · exact known _ h.1 h.2
    · rfl
  have outside (i j : ℕ) (ij : i < j) (bj : j ≤ n) (known : ∀ x y z,
      0 < x → x < y → y < z → z ≤ n → t x y z=T x y z) (pi : 0 < i) :
      (∑ k∈range n,if k+1 < i then t (k+1) i j else if j < k+1 then t i j (k+1) else 0)=
        ∑ k∈range n,if k+1 < i then T (k+1) i j else if j < k+1 then T i j (k+1) else 0 := by
    apply sum_congr rfl; intro k hk; have h := mem_range.mp hk; split_ifs with l r
    · exact known _ _ _ (by omega) l ij bj
    · exact known _ _ _ pi ij r (by omega)
    · rfl
  constructor
  · constructor
    · intro obs; have root i j (pi : 0 < i) (ij : i < j) (bj : j ≤ n) : t 0 i j=T 0 i j := by
        have rev := congrArg Prod.snd (obs i j ij bj); dsimp only [gaps] at rev
        rw [inside i j (fun k h l ↦ given i k j pi h l bj)] at rev
        have fwd := congrArg Prod.fst (obs i j ij bj); dsimp only [gaps] at fwd
        rw [ite_eq_left pi,ite_eq_left pi,outside i j ij bj given pi,add_right_cancel rev] at fwd
        exact add_left_cancel (add_right_cancel fwd)
      have all i j k (a : i < j) (b : j < k) (c : k ≤ n) : t i j k=T i j k := by
        rcases Nat.eq_zero_or_pos i with rfl|pos
        · exact root _ _ a b c
        · exact given _ _ _ pos a b c
      refine ⟨?_,all⟩; intro i j h bj; have e := congrArg Prod.snd (obs i j h bj)
      dsimp only [gaps] at e; rw [inside i j (fun k a b ↦ all _ _ _ a b bj)] at e
      exact add_right_cancel e
    · rintro ⟨pair,tri⟩ i j ij bj; dsimp only [gaps]
      rw [pair _ _ ij bj,inside i j (fun k a b ↦ tri _ _ _ a b bj)]
      have ext (k : ℕ) (hk : k∈range n) :
          (if k+1 < i then t (k+1) i j else if j < k+1 then t i j (k+1) else 0)=
            (if k+1 < i then T (k+1) i j else if j < k+1 then T i j (k+1) else 0) := by
        have h := mem_range.mp hk; split_ifs with a b
        · exact tri _ _ _ a ij bj
        · exact tri _ _ _ ij b (by omega)
        · rfl
      rw [sum_congr rfl ext]; by_cases h : 0 < i
      · simp [h,tri 0 i j h ij bj]
      · simp [h]
  · intro a b u v; refine ⟨by norm_num [u,v],by norm_num [a,b],?_⟩; intro i j ij bj
    have bound : i ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> norm_num [a,b,u,v,gaps,sum_range_succ] at *

end MathlibExt.Probability.CyclicWitnessGapRootCompletion

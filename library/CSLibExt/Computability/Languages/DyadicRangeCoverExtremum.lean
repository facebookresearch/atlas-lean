/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Exact dyadic covers of a leaf interval -/

@[expose] public section
namespace RangeFragments

/-- **A bill counts complete subtrees covering precisely the requested leaves.**
A query is restricted to the node's dyadic block. A disjoint block costs zero and a
fully covered block may be taken for one piece. Alternatively both children may be
covered separately; no leaves outside the interval may be selected.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary tree shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered full binary tree shapes. Defined here. -/
inductive Cover (l r : Nat) : Nat → Nat → Nat → Prop where
  | empty {h s} : r ≤ s ∨ s + 2 ^ h ≤ l ∨ r ≤ l → Cover l r h s 0
  | whole {h s} : l ≤ s → s + 2 ^ h ≤ r → Cover l r h s 1
  | split {h s a b} : Cover l r h s a → Cover l r h (s+2^h) b → Cover l r (h+1) s (a+b)

/-- **The canonical count stops at empty or fully covered blocks and otherwise splits.**
The block starts at $s$ and contains $2^h$ leaves. The query uses an exclusive end.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary tree shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary forks. The interval cover is local. Defined here. -/
def pieces (l r : Nat) : Nat → Nat → Nat
  | 0,s => if l ≤ s ∧ s < r then 1 else 0
  | h+1,s => if r ≤ s ∨ s+2^(h+1) ≤ l ∨ r ≤ l then 0 else if l ≤ s ∧ s+2^(h+1) ≤ r then 1 else
      pieces l r h s+pieces l r h (s+2^h)

private theorem zero {l r s} (h) (no : r ≤ s ∨ s + 2 ^ h ≤ l ∨ r ≤ l) : pieces l r h s=0 := by
  cases h with
  | zero => simp only [pieces]; split_ifs <;> simp_all; omega
  | succ h => simp [pieces,no]
private theorem full {l r s} (h) (lo : l ≤ s) (hi : s + 2 ^ h ≤ r) : pieces l r h s=1 := by
  have pos : 0 < 2^h := by positivity
  cases h with
  | zero => simp [pieces] at *; omega
  | succ h => rw [pieces,ite_eq_right (by omega),ite_eq_left ⟨lo,hi⟩]
private theorem someLeaf {l r s i} (h) (a : l ≤ i) (b : i < r) (c : s ≤ i) (d : i < s + 2 ^ h) :
    0 < pieces l r h s := by
  induction h generalizing s with
  | zero => simp at d; rw [pieces,ite_eq_left (by omega)]; decide
  | succ h ih => rw [pieces,ite_eq_right (by omega)]; split_ifs; · decide
                 by_cases lt : i < s + 2 ^ h
                 · have := ih c lt; omega
                 · have e := ih (s:=s+2^h) (by omega) (by rw [pow_succ] at d; omega); omega

/-- **The sharp worst minimum at height at least two is twice the height minus two.**
The recursion gives the least number of complete subtrees for each individual leaf
interval. Among all intervals in the perfect tree of height $h+2$, the largest such
minimum is $2h+2$. It is attained by excluding just the two extreme leaves. Both
empty intervals and the entire tree are permitted as queries.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary tree shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the binary shape. The sharp cover bound is local. Proved here. -/
theorem optimum (l r h s : Nat) :
    IsLeast {n | Cover l r h s n} (pieces l r h s) ∧
    ∀ d,IsGreatest {n | ∃ a b,a ≤ b ∧ b ≤ 2^(d+2) ∧ pieces a b (d+2) 0=n} (2*d+2) := by
  have exists' (h s) : Cover l r h s (pieces l r h s) := by
    induction h generalizing s with
    | zero => rw [pieces]; split_ifs with good
              · exact .whole good.1 (by simp; omega)
              · exact .empty (by simp; omega)
    | succ h ih => rw [pieces]; split_ifs with no all'
                   · exact .empty no
                   · exact .whole all'.1 all'.2
                   · exact .split (ih s) (ih _)
  have least {h s n} (c : Cover l r h s n) : pieces l r h s ≤ n := by
    induction c with
    | empty no => simp [zero _ no]
    | whole lo hi => simp [full _ lo hi]
    | @split h s a b x y ix iy =>
      rw [pieces]; split_ifs with no all' <;> try omega
      have p : 0 < 2^h := by positivity
      have p' : 0 < 2^(h+1) := by positivity
      have z := someLeaf (l:=l) (r:=r) (s:=s) (i:=s) h all'.1 (by omega) le_rfl (by omega)
      omega
  have side (l r s h : Nat) (one : l ≤ s ∨ s+2^(h+1) ≤ r) : pieces l r (h+1) s ≤ h+1 := by
    induction h generalizing s with
    | zero => simp only [pieces,pow_zero]; split_ifs <;> omega
    | succ h ih =>
      let k := 2^(h+1); have pos : 0 < k := by dsimp [k]; positivity
      rw [pieces]; split_ifs with no all' <;> try omega
      have size : 2^(h+1+1)=k+k := by dsimp [k]; rw [pow_succ]; omega
      rcases one with left|right
      · by_cases b : r ≤ s+k
        · rw [zero _ (Or.inl b)]; have := ih s (Or.inl left); omega
        · rw [full _ left (by omega)]; have v := ih (s+2^(h+1)) (Or.inl (by omega)); omega
      · by_cases b : s+k ≤ l
        · rw [zero _ (Or.inr (Or.inl b))]; have v := ih (s+2^(h+1)) (Or.inr (by omega)); omega
        · rw [full _ (s:=s+k) (by omega) (by omega)]; have := ih s (Or.inr (by omega)); omega
  have worst (l r s d : Nat) : pieces l r (d+2) s ≤ 2*d+2 := by
    induction d generalizing s with
    | zero =>
      have unit (s : Nat) : pieces l r 1 s ≤ 1 := by
        simp only [pieces,pow_zero]; split_ifs <;> omega
      rw [pieces]; split_ifs <;> have := unit s <;> have := unit (s+2^1) <;> omega
    | succ d ih => rw [pieces]; split_ifs <;> try omega
                   let k := 2^(d+2); by_cases cross : l ≤ s+k ∧ s+k ≤ r
                   · have x := side l r s (d+1) (Or.inr cross.2)
                     have y := side l r (s+k) (d+1) (Or.inl cross.1)
                     change pieces l r (d+2) s ≤ _ at x
                     change pieces l r (d+2) (s+2^(d+2)) ≤ _ at y; omega
                   · rcases le_total r (s+k) with b|b
                     · rw [zero _ (Or.inl b)]; have := ih s; omega
                     · have m : s+k ≤ l := by omega
                       rw [zero _ (Or.inr (Or.inl m))]; have := ih (s+2^(d+2)); omega
  have local' (h s l r L R : Nat)
      (eq : ∀ i,s ≤ i → i < s + 2 ^ h → (l ≤ i ∧ i < r ↔ L ≤ i ∧ i < R)) :
      pieces l r h s=pieces L R h s := by
    induction h generalizing s with
    | zero => have m := eq s le_rfl (by simp); simp [pieces,m]
    | succ h ih =>
      have pos : 0 < 2^h := by positivity
      have z : 2^(h+1)=2^h+2^h := by rw [pow_succ]; omega
      have dis : (r ≤ s ∨ s+2^(h+1) ≤ l ∨ r ≤ l) ↔ (R ≤ s ∨ s+2^(h+1) ≤ L ∨ R ≤ L) := by
        constructor <;> intro hr <;> by_contra! no
        · have m := eq (max s L) (by omega) (by omega); omega
        · have m := eq (max s l) (by omega) (by omega); omega
      have whole : (l ≤ s ∧ s+2^(h+1) ≤ r) ↔ (L ≤ s ∧ s+2^(h+1) ≤ R) := by
        have a := eq s le_rfl (by omega); have b := eq (s+2^(h+1)-1) (by omega) (by omega); omega
      rw [pieces,pieces]; simp only [dis,whole]; split_ifs <;> try rfl
      congr 1 <;> apply ih <;> intro i p q <;> apply eq <;> omega
  have near (s d : Nat) : pieces s (s+2^(d+1)-1) (d+1) s=d+1 ∧
      pieces (s+1) (s+2^(d+1)) (d+1) s=d+1 := by
    induction d generalizing s with
    | zero => simp [pieces]
    | succ d ih =>
      let k := 2^(d+1); have p : 1 < k := by dsimp [k]; exact one_lt_pow₀ (by decide) (by omega)
      have z : 2^(d+1+1)=k+k := by rw [pow_succ]; dsimp [k]; omega
      constructor
      · rw [pieces,ite_eq_right (by omega),ite_eq_right (by omega),full _ le_rfl (by omega)]
        have e := local' (d+1) (s+k) s (s+2^(d+1+1)-1) (s+k) (s+k+k-1) (by omega)
        rw [e,(ih (s+k)).1]; omega
      · rw [pieces,ite_eq_right (by omega),ite_eq_right (by omega),
          full _ (s:=s+k) (by omega) (by omega)]
        have e := local' (d+1) s (s+1) (s+2^(d+1+1)) (s+1) (s+k) (by omega)
        rw [e,(ih s).2]
  refine ⟨⟨exists' h s,fun _ v => least v⟩,?_⟩; intro d
  have k : 1 < 2^(d+1) := one_lt_pow₀ (by decide) (by omega)
  have z : 2^(d+2)=2^(d+1)+2^(d+1) := by rw [pow_succ]; omega
  refine ⟨⟨1,2^(d+2)-1,by omega,by omega,?_⟩,?_⟩
  · rw [pieces,ite_eq_right (by omega),ite_eq_right (by omega)]
    let m := 2^(d+1)
    have e1 := local' (d+1) 0 1 (2^(d+2)-1) 1 (0+m) (by intro; omega)
    have e2 := local' (d+1) m 1 (2^(d+2)-1) m (m+2^(d+1)-1) (by intro; omega)
    have left := (near 0 d).2; have right := (near m d).1
    dsimp only [m] at e1 e2 right; simp only [Nat.zero_add] at *; omega
  · rintro _ ⟨l,r,_,_,rfl⟩; exact worst l r 0 d

end RangeFragments

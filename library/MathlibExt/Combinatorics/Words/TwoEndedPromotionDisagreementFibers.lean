/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! # Recovering binary data from two-ended promotion bills -/

@[expose] public section
namespace EndShift

private def gap (a b : Bool) : ℤ := if a=b then 0 else 1

/-- **Count changes before a chosen position.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed words. The prefix change counter is local. Defined here. -/
def turns (x : Nat → Bool) : Nat → ℤ
  | 0 => 0 | i+1 => turns x i+(if x i=x (i+1) then 0 else 1)

/-- **A promotion charges crossed changes and a comparison at the destination.**
At position $i$ separately move its bit to the front and to the back of the word
on positions zero through $n$. Only positions in this interval are queried.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed symbols. The Hamming bills are local. Defined here. -/
def bills (x : Nat → Bool) (n i : Nat) :=
  (turns x i+(if x i=x 0 then 0 else 1),turns x n-turns x i+(if x i=x n then 0 else 1))

private def U (b c : Bool) := b=false ∧ c=true
private def B (z b c : Bool) := c=z ∧ b≠c
private def jump (p : Prop) [Decidable p] : ℤ := if p then 2 else 0
private instance (a b : Bool) : Decidable (U a b) := inferInstanceAs (Decidable (_ ∧ _))
private instance (z a b : Bool) : Decidable (B z a b) := inferInstanceAs (Decidable (_ ∧ _))
private theorem uj (b c : Bool) : gap b c+gap c false=gap b false+jump (U b c) := by
  cases b <;> cases c <;> decide
private theorem bj (b c z : Bool) : gap b c+gap b z=gap c z+jump (B z b c) := by
  cases b <;> cases c <;> cases z <;> decide
private theorem oddB (b c : Bool) : B true b c ↔ U b c := by cases b <;> cases c <;> decide
private theorem dis (b c : Bool) (h : B false b c) : ¬U b c := fun u => by
  have e := h.1; have f := u.2; simp_all
private theorem evenStep (b c d : Bool) (u : U b c ↔ U b d) (v : B false b c ↔ B false b d) :
    c=d := by cases b <;> cases c <;> cases d <;> simp_all [U,B]
private theorem jeq (p q : Prop) [Decidable p] [Decidable q] : jump p=jump q ↔ (p ↔ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [jump,a,b]
private theorem delta (x : Nat → Bool) (xs : x 0 = false) (n i : Nat) :
    (bills x n (i+1)).1=(bills x n i).1+jump (U (x i) (x (i+1))) ∧
      (bills x n i).2=(bills x n (i+1)).2+jump (B (x n) (x i) (x (i+1))) := by
  change turns x (i+1)+gap (x (i+1)) (x 0)=turns x i+gap (x i) (x 0)+_ ∧
    turns x n-turns x i+gap (x i) (x n)=turns x n-turns x (i+1)+gap (x (i+1)) (x n)+_
  have e : turns x (i+1)=turns x i+gap (x i) (x (i+1)) := rfl
  rw [xs,e]; exact ⟨by linarith [uj (x i) (x (i+1))],by linarith [bj (x i) (x (i+1)) (x n)]⟩
private theorem stay (x : Nat → Bool) l r (le : l ≤ r) (lo : x l = false)
    (h : ∀ j, l ≤ j → j < r → ¬U (x j) (x (j+1))) : x r=false := by
  induction r, le using Nat.le_induction with
  | base => exact lo
  | succ j lj ih =>
    have f := ih (fun t lt tj => h t lt (by omega)); have no := h j lj (by omega)
    cases e : x (j+1); · rfl
    exact (no ⟨f,e⟩).elim

/-- **Two-ended promotion bills recover an even-change word and isolate odd-change ambiguity.**
Complementation preserves both bills, so normalize the first bit to zero. If the
last bit is zero the entire word is identified. If it is one the observations tell
exactly which edges depart from zero to one. Between consecutive such departures
there is a single return, which can occupy any intervening edge. Its position is
ambiguous only when there is more than one such edge.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The two-ended disagreement inverse is local. Proved here. -/
theorem aliases (n : Nat) (x y : Nat → Bool) (xs : x 0 = false) (ys : y 0 = false) :
    let up := fun (a : Nat → Bool) i => a i=false ∧ a (i+1)=true
    ((∀ i ≤ n,bills x n i=bills y n i) ↔ ((∀ i ≤ n,x i=y i) ∨
      (x n=true ∧ y n=true ∧ ∀ i < n,(up x i ↔ up y i)))) ∧
      ∀ l r,l < r → x l=true → x r=false → (∀ j,l ≤ j → j < r → ¬up x j) →
        ∃! j,l ≤ j ∧ j < r ∧ x j=true ∧ x (j+1)=false := by
  intro up
  let marks := fun (a b : Nat → Bool) => ∀ i < n,(U (a i) (a (i+1)) ↔ U (b i) (b (i+1))) ∧
    (B (a n) (a i) (a (i+1)) ↔ B (b n) (b i) (b (i+1)))
  have equiv : (∀ i ≤ n,bills x n i=bills y n i) ↔ marks x y := by
    constructor
    · intro obs i lt; obtain ⟨a,b⟩ := delta x xs n i; obtain ⟨c,d⟩ := delta y ys n i
      rw [obs i lt.le,obs _ (by omega)] at a b
      exact ⟨(jeq ..).1 (by linarith [a,c]),(jeq ..).1 (by linarith [b,d])⟩
    · intro m
      have front i (le : i≤n) : (bills x n i).1=(bills y n i).1 := by
        induction i with
        | zero => simp [bills,turns]
        | succ i ih => have h := m i (by omega)
                       rw [(delta x xs n i).1,(delta y ys n i).1,ih (by omega),(jeq ..).2 h.1]
      have rear k i (eq : i+k=n) : (bills x n i).2=(bills y n i).2 := by
        induction k generalizing i with
        | zero => obtain rfl : i=n := by omega
                  simp [bills]
        | succ k ih => have h := m i (by omega)
                       rw [(delta x xs n i).2,(delta y ys n i).2,ih (i+1) (by omega),(jeq ..).2 h.2]
      exact fun i le => Prod.ext (front i le) (rear (n-i) i (by omega))
  have clash a b (sa : a 0=false) (last : a n=true) (other : b n=false) (m : marks a b) :
      False := by
    have f := stay a 0 n (by omega) sa (by
      intro j _ lt u; obtain ⟨v,w⟩ := m j lt; rw [last,other,oddB] at w
      exact dis _ _ (w.mp u) (v.mp u))
    simp_all
  constructor
  · rw [equiv]; constructor
    · intro m; cases xe : x n <;> cases ye : y n
      · left; intro i le; induction i with
        | zero => exact xs.trans ys.symm
        | succ i ih => obtain ⟨u,b⟩ := m i (by omega); rw [xe,ye] at b
                       rw [ih (by omega)] at b u; exact evenStep _ _ _ u b
      · exact (clash y x ys ye xe (fun i lt => ⟨(m i lt).1.symm,(m i lt).2.symm⟩)).elim
      · exact (clash x y xs xe ye m).elim
      · exact Or.inr ⟨rfl,rfl,fun i lt => (m i lt).1⟩
    · rintro (same|⟨xe,ye,same⟩) i lt
      · rw [same i lt.le,same n le_rfl,same (i+1) (by omega)]; exact ⟨Iff.rfl,Iff.rfl⟩
      · exact ⟨same i lt,by rw [xe,ye,oddB,oddB]; exact same i lt⟩
  · intro l r lt left right no; have ex : ∃ i,l ≤ i ∧ x i=false := ⟨r,lt.le,right⟩
    let k := Nat.find ex; have kp : l ≤ k ∧ x k=false := Nat.find_spec ex
    have kr : k≤r := Nat.find_min' ex ⟨lt.le,right⟩
    have lk : l < k := by
      by_contra! le; have eq : l=k := by omega
      rw [eq] at left; have z := kp.2; simp_all
    have prev : x (k-1)=true := by
      have f := Nat.find_min ex (show k-1<k by omega)
      cases e : x (k-1); · exact (f ⟨by omega,e⟩).elim
      rfl
    have last : x (k-1+1)=false := by simpa [Nat.sub_add_cancel (by omega : 1≤k)] using kp.2
    refine ⟨k-1,⟨by omega,by omega,prev,last⟩,?_⟩
    rintro j ⟨jl,jr,hi,lo⟩; by_contra ne; by_cases hj : j < k-1
    · exact Nat.find_min ex (show j+1<k by omega) ⟨by omega,lo⟩
    · have e := stay x k j (by omega) kp.2 (fun t kt tj => no t (by omega) (by omega)); simp_all

end EndShift

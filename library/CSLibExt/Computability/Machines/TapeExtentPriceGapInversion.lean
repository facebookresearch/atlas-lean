/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Recovering a tape gap histogram from optimal extent-backup bills -/

@[expose] public section
namespace ExtentBill

/-- **A backup plan produces the lengths of the contiguous extents actually copied.**
The first required cell has already been included in the active span. Each gap counts
unrequired cells strictly between two consecutive required cells. A true decision
starts a new extent; a false decision extends through the gap and next required cell.
A missing or surplus decision makes the plan invalid.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed tape cells. Extent copying is local. Defined here. -/
def spans (active : Nat) : List Nat → List Bool → Option (List Nat)
  | [],[] => some [active]
  | g::gs,b::bs => if b then (spans 1 gs bs).map (active::·) else spans (active+g+1) gs bs
  | _,_ => none

/-- **A backup bill charges one fee per extent in addition to the number of copied cells.**
The gap list describes a nonempty layout; an empty gap list describes one cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape positions. The fee curve is local. Defined here. -/
def bill (h : Nat) (g : List Nat) (plan : List Bool) :=
  (spans 1 g plan).map (fun s => s.sum+h*s.length)

/-- **The optimal-price curve adds a capped contribution for each internal gap.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the tape model. The price observable is local. Defined here. -/
def price (h : Nat) (g : List Nat) := 1+g.length+h+(g.map (min h)).sum

/-- **Optimal bills determine gap multiplicities. For a given ordered gap list, the
local rule characterises every optimal break plan.**
Open a new extent if opening is strictly cheaper, copy the gap if copying is strictly
cheaper, and allow either decision on a tie. Raising the fee by one charges the first extent once
and one further unit for each gap strictly above the old price. A second difference
therefore recovers the number of gaps of each positive length; the price at zero
recovers the total gap count and hence the number of zeros. No gap order is observable.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
addressed cells. The optimization and inverse are local. Proved here. -/
theorem invert (g : List Nat) :
    (∀ h,IsLeast {n | ∃ bs,bill h g bs=some n} (price h g) ∧
      ∀ bs,bill h g bs=some (price h g) ↔ List.Forall₂
        (fun x b => if b then h ≤ x else x ≤ h) g bs) ∧
    (∀ h,price (h+1) g=price h g+1+g.countP (fun x => h < x)) ∧
      ∀ u : List Nat,(∀ h,price h u=price h g) ↔ u.Perm g := by
  have plan (h a) (s : List Nat) (bs : List Bool) :
      let opt := a+s.length+h+(s.map (min h)).sum
      (∀ t,spans a s bs=some t → opt ≤ t.sum+h*t.length) ∧
      ((∃ t,spans a s bs=some t ∧ t.sum+h*t.length=opt) ↔
        List.Forall₂ (fun x b => if b then h ≤ x else x ≤ h) s bs) := by
    induction s generalizing a bs with
    | nil => cases bs <;> simp [spans]
    | cons x s ih => cases bs with
      | nil => simp [spans]
      | cons b bs =>
        cases b
        · obtain ⟨lb,eq⟩ := ih (a+x+1) bs
          simp only [spans,Bool.false_eq_true,ite_false,List.length_cons,
            List.map_cons,List.sum_cons,
            List.forall₂_cons]; constructor
          · intro t m; have := lb t m; omega
          · constructor
            · rintro ⟨t,m,hit⟩; have := lb t m; refine ⟨by omega,eq.1 ⟨t,m,by omega⟩⟩
            · rintro ⟨le,ok⟩; obtain ⟨t,m,v⟩ := eq.2 ok; exact ⟨t,m,by omega⟩
        · obtain ⟨lb,eq⟩ := ih 1 bs
          simp only [spans,ite_true,List.map_cons,List.sum_cons,List.length_cons,List.forall₂_cons]
          constructor
          · intro t hit; obtain ⟨v,m,rfl⟩ := Option.map_eq_some_iff.mp hit; have := lb v m
            simp [Nat.mul_succ]; omega
          · constructor
            · rintro ⟨t,hit,val⟩; obtain ⟨v,m,rfl⟩ := Option.map_eq_some_iff.mp hit
              have := lb v m; simp [Nat.mul_succ] at val; refine ⟨by omega,eq.1 ⟨v,m,by omega⟩⟩
            · rintro ⟨le,ok⟩; obtain ⟨v,m,val⟩ := eq.2 ok
              exact ⟨a::v,by simp [m],by simp [Nat.mul_succ]; omega⟩
  have delta (s : List Nat) (h) : price (h+1) s=price h s+1+s.countP (fun x => h < x) := by
    have caps : (s.map (min (h+1))).sum=(s.map (min h)).sum+s.countP (fun x => h < x) := by
      induction s with
      | nil => rfl
      | cons x s ih => by_cases hx : h < x <;> simp [ih,hx] <;> omega
    dsimp [price]; omega
  have drop (s : List Nat) (h) :
      s.countP (fun x => h < x)=s.count (h+1)+s.countP (fun x => h+1 < x) := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      simp only [List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq,ih]
      split_ifs <;> omega
  have zeros (s : List Nat) : s.length=s.count 0+s.countP (fun x => 0 < x) := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      simp only [List.length_cons,List.count_cons,List.countP_cons,beq_iff_eq,decide_eq_true_eq,ih]
      split_ifs <;> omega
  refine ⟨?_,delta g,?_⟩
  · intro h; have best (b) : bill h g b=some (price h g) ↔ List.Forall₂
        (fun x f => if f then h ≤ x else x ≤ h) g b := by
      simpa [bill,price,Option.map_eq_some_iff] using (plan h 1 g b).2
    have feasible : ∃ b,bill h g b=some (price h g) := by
      refine ⟨g.map (fun x => decide (h ≤ x)),(best _).2 ?_⟩
      clear best
      induction g with
      | nil => exact .nil
      | cons x g ih => exact .cons (by by_cases e : h ≤ x <;> simp [e]; omega) ih
    refine ⟨⟨feasible,?_⟩,best⟩; rintro _ ⟨b,hit⟩
    obtain ⟨v,m,rfl⟩ := Option.map_eq_some_iff.mp hit; exact (plan h 1 g b).1 _ m
  · intro u; constructor
    · intro eq; apply List.perm_iff_count.mpr; intro n
      have tails (h) : u.countP (fun x => h < x)=g.countP (fun x => h < x) := by
        have a := delta u h; have b := delta g h; rw [eq,eq] at a; omega
      cases n with
      | zero =>
        have base (s : List Nat) : (s.map (min 0)).sum=0 := by
          induction s with | nil => rfl | cons x s ih => simpa using ih
        have l := eq 0; simp only [price,base,Nat.add_zero] at l
        have a := zeros u; have b := zeros g; have d := tails 0; omega
      | succ n => have a := drop u n; have b := drop g n; rw [tails,tails] at a; omega
    · intro perm h; dsimp [price]; rw [perm.length_eq,(perm.map (min h)).sum_eq]

end ExtentBill

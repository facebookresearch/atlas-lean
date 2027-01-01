/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Missing unit tape-head moves between exact checkpoints -/

@[expose] public section
namespace HeadBridge
open Finset

/-- **The unknown slots are exactly the ticks whose movement was not recorded.**
True denotes a right move and false a left move. The start and end addresses are on the
two-sided integer tape, with no boundary or other restriction between checkpoints.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies unit head moves. Defined here. -/
def holes {n : Nat} (w : Fin n → Option Bool) := univ.filter (fun i => w i=none)

/-- **The recorded drift is the net displacement from the known directions alone.**
A missing slot contributes zero here, not a physical stay.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes left and right tape motion. Defined here. -/
def drift {n : Nat} (w : Fin n → Option Bool) : Int := ∑ i,match w i with
  | some true => 1 | some false => -1 | none => 0

/-- **A completion lists the missing slots assigned right; all other missing slots go left.**
The endpoint equation includes the recorded drift. This representation counts each filling
once and cannot change the direction of a known move.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies the head displacement of a step. Defined here. -/
def Fills {n : Nat} (w : Fin n → Option Bool) (x y : Int) :=
  {R : Finset (Fin n) // R ⊆ holes w ∧ y=x+drift w+2*(R.card:Int)-(holes w).card}

/-- **Feasible erased blocks satisfy a parity and range test, and their counts multiply.**
For an odd residual displacement relative to the number of holes, no filling exists.
Otherwise the required number of right moves among the holes fixes a binomial coefficient,
provided that number lies in range. Consecutive blocks use the supplied adjoining
checkpoint positions, so their filling choices are independent. With no blocks
the count is one; a zero-length block contributes one exactly for equal endpoints, otherwise zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
unit tape motion. Proved here. -/
theorem checkpoints (b : Nat) (len : Fin b → Nat) (log : (i : Fin b) → Fin (len i) → Option Bool)
    (pos : Fin (b + 1) → Int) :
    let H := fun i => (holes (log i)).card
    let r := fun i => pos i.succ-pos i.castSucc-drift (log i)+(H i:Int)
    let feasible := fun i => 0≤r i ∧ r i≤2*(H i:Int) ∧ r i%2=0
    let V := fun (i : Fin b) => Fills (log i) (pos i.castSucc) (pos i.succ)
    (∀ i,Nonempty (V i) ↔ feasible i) ∧
    Nat.card ((i : Fin b) → V i)=∏ i,if feasible i then (H i).choose ((r i/2).toNat) else 0 := by
  classical
  intro H r feasible V
  have finiteV (i : Fin b) : Finite (V i) := Finite.of_injective Subtype.val Subtype.val_injective
  have count (i : Fin b) : Nat.card (V i)=
      if feasible i then (H i).choose ((r i/2).toNat) else 0 := by
    by_cases h : feasible i
    · rw [ite_eq_left h]; obtain ⟨nn,lim,even⟩ := h
      let F := (holes (log i)).powersetCard ((r i/2).toNat)
      let iso : V i ≃ F := {
        toFun := fun v => ⟨v.val,mem_powersetCard.mpr ⟨v.property.1,by
          have net := v.property.2
          change _=pos i.castSucc+drift (log i)+2*(v.val.card:Int)-H i at net
          dsimp only [r] at *; omega⟩⟩
        invFun := fun u => ⟨u.val,(mem_powersetCard.mp u.property).1,by
          have z := (mem_powersetCard.mp u.property).2
          change _=pos i.castSucc+drift (log i)+2*(u.val.card:Int)-H i
          dsimp only [r] at *; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      rw [Nat.card_congr iso,Nat.card_eq_fintype_card,Fintype.card_coe]; exact card_powersetCard ..
    · rw [ite_eq_right h]; have : IsEmpty (V i) := ⟨fun v => h (by
          have cap := card_le_card v.property.1; have net := v.property.2
          change _≤H i at cap; change _=pos i.castSucc+drift (log i)+2*(v.val.card:Int)-H i at net
          dsimp [feasible,r]; omega)⟩
      exact Nat.card_of_isEmpty
  refine ⟨?_,by rw [Nat.card_pi]; exact prod_congr rfl (fun i _ => count i)⟩
  intro i; have hz : 0<Nat.card (V i) ↔ Nonempty (V i) := by
    simp only [Nat.card_pos_iff]; exact and_iff_left (finiteV i)
  rw [←hz,count]; by_cases h : feasible i
  · rw [ite_eq_left h]; constructor
    · exact fun _ => h
    · intro _; apply Nat.choose_pos; obtain ⟨nn,le,_⟩ := h; omega
  · simp [h]

/-- **The subset encoding computes the same endpoint as summing the fully restored trace.**
Known moves remain unchanged. On missing ticks membership means a right move, and
nonmembership means a left move. The sum of these actual signed unit steps is exactly
the displacement used in the checkpoint criterion.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the signed unit motion. Proved here. -/
theorem decode {n : Nat} (w : Fin n → Option Bool) (R : Finset (Fin n)) (sub : R ⊆ holes w) :
    (∑ i : Fin n,if (w i).getD (decide (i ∈ R)) then (1:Int) else -1)=
      drift w+2*(R.card:Int)-(holes w).card := by
  classical
  let known (i : Fin n) : Int := match w i with | some true => 1 | some false => -1 | none => 0
  have per (i : Fin n) : (if (w i).getD (decide (i ∈ R)) then (1:Int) else -1)=
      known i+2*(if i ∈ R then 1 else 0)-(if i ∈ holes w then 1 else 0) := by
    by_cases h : i ∈ R
    · have e := (mem_filter.mp (sub h)).2; simp [known,holes,e,h]
    · cases e : w i with
      | none => simp [known,holes,e,h]
      | some b => cases b <;> simp [known,holes,e,h]
  have sel (S : Finset (Fin n)) : univ.filter (fun i => i ∈ S)=S := by ext; simp
  simp only [per,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_boole,sel]; rfl

end HeadBridge

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Sparse space-time measurements of parallel right slides -/

@[expose] public section
namespace SlideClock
open Finset

/-- **A one-rank advances by at most one, and may not enter a just-vacated place.**
At each clock, rank $i$ reports the number of zeroes before that one. Nondecreasing
rank counts represent ordered positions. An increment uses an old gap, not a gap
created by the next one at the same tick. A fixed finite word may be represented
by adding a constant exterior tail to its rank profile.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary words. The simultaneous slide convention is local. Defined here. -/
def legal (v : Nat → Nat → Nat) := ∀ t i,v t i≤v (t+1) i ∧
  v (t+1) i≤v t i+1 ∧ v (t+1) i≤v t (i+1)

/-- **Pairwise oblique delay bounds exactly characterize completion of a noisy slide movie.**
Finitely many measurements may refer to different ranks at different clocks; neither endpoint
frame is required. The same nonnegative error allowance applies to each reading.
A reading at a lower or equal rank may exceed the other reading by at most twice the
allowance plus the positive part of the difference of their clock-plus-rank coordinates.
This includes two readings of the same rank.
These constraints suffice jointly. A least legal movie fitting all measurements
exists whenever they hold, including for an empty observation panel.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
words. The partial clock-and-rank interpolation theorem is local. Proved here. -/
theorem complete {J : Type*} [Finite J] (t i h : J → Nat) (e : Nat) :
    let fits := fun (v : Nat → Nat → Nat) => ∀ j,h j≤v (t j) (i j)+e ∧ v (t j) (i j)≤h j+e
    let allowance := fun a b => t a+i a-(t b+i b)
    (∃ v,legal v ∧ fits v ∧ ∀ w,legal w → fits w → ∀ T I,v T I ≤ w T I) ↔
      (∀ a b : J, i a ≤ i b → h a ≤ h b+2*e+allowance a b) := by
  classical
  let := Fintype.ofFinite J
  intro fits allowance
  have cone v (hv : legal v) T S x y (xy : x≤y) : v T x≤v S y+(T+x-(S+y)) := by
    have time z : Monotone (fun n => v n z) := monotone_nat_of_le_succ (fun k => (hv k z).1)
    have rank z : Monotone (v z) := monotone_nat_of_le_succ (fun k =>
      ((hv z k).1).trans (hv z k).2.2)
    induction T generalizing x with
    | zero => have a : v 0 x ≤ v S x := time x (Nat.zero_le S); have b := rank S xy; omega
    | succ T ih =>
      by_cases ts : T+1≤S
      · have a : v (T+1) x ≤ v S x := time x ts; have b:=rank S xy; omega
      by_cases same : x=y
      · subst y; have a:=ih x le_rfl; have b:=(hv T x).2.1; omega
      · have a:=ih (x+1) (by omega); have b:=(hv T x).2.2; omega
  constructor
  · rintro ⟨v,hv,f,_⟩ a b ab; have c:=cone v hv (t a) (t b) _ _ ab
    have x:=(f a).1; have y:=(f b).2; dsimp only [allowance]; omega
  · intro bounded
    let ray := fun (j : J) T I => if i j≤I then h j-e-(t j+i j-(T+I)) else 0
    let v := fun T I => univ.sup (fun j => ray j T I)
    have hit j T I : ray j T I≤v T I := le_sup (f:=fun j => ray j T I) (mem_univ j)
    have laws j : legal (ray j) := by
      intro T I; dsimp only [ray]; split_ifs <;> omega
    have lv : legal v := by
      intro T I; refine ⟨Finset.sup_le ?_,Finset.sup_le ?_,Finset.sup_le ?_⟩ <;> intro j _
      · exact ((laws j T I).1).trans (hit j _ _)
      · have a:=(laws j T I).2.1; have b:=hit j T I; omega
      · exact ((laws j T I).2.2).trans (hit j _ _)
    refine ⟨v,lv,?_,?_⟩
    · intro j; constructor
      · have a:=hit j (t j) (i j); simp [ray] at a; omega
      · apply Finset.sup_le; intro k _; dsimp only [ray]; split_ifs with ki
        · have b:=bounded k j ki; dsimp [allowance] at b; omega
        · omega
    · intro w lw fw T I; apply Finset.sup_le; intro j _; dsimp only [ray]; split_ifs with ji
      · have c := cone w lw (t j) T (i j) I ji; have x := (fw j).1; omega
      · omega

end SlideClock

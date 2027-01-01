/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

private lemma minimaxGap (a b c d : ℝ) :
    min (max a b) (max c d)-max (min a c) (min b d)=
      max 0 (max (min a d-max b c) (min b c-max a d)) := by
  grind

/-- **The commutator of two coordinate polarizations is a diagonal separation gap.**
On a finite family of square faces, sort along one bit by placing the smaller value
at false and the larger at true; then sort along the other bit. Reversing the order
only changes the off-diagonal entries. On each face their signed changes are opposite
and have magnitude equal to the positive separation between its two diagonals, or
zero if the closed value intervals of the diagonals meet. Thus the two sorts commute
exactly when those intervals intersect on every face. Their squared discrepancy summed
over the table equals twice the sum of the squared face gaps, without genericity or
no-tie assumptions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.52, p. 65, defines coordinate polarization and asks about its
effects on norms, influence and stability. The two-order defect and commutation criterion are
proved here. -/
theorem polarization_order_defect {I : Type*} [Fintype I] (f : I → Bool → Bool → ℝ) :
    let row := fun (g : I → Bool → Bool → ℝ) i x (y : Bool) =>
      if y then max (g i x false) (g i x true) else min (g i x false) (g i x true)
    let col := fun (g : I → Bool → Bool → ℝ) i (x : Bool) y =>
      if x then max (g i false y) (g i true y) else min (g i false y) (g i true y)
    let gap := fun i => max 0 (max
      (min (f i false false) (f i true true)-max (f i false true) (f i true false))
      (min (f i false true) (f i true false)-max (f i false false) (f i true true)))
    let delta := fun i x y => col (row f) i x y-row (col f) i x y
    (∀ i,delta i false false=0 ∧ delta i true true=0 ∧ delta i false true=gap i ∧
      delta i true false= -gap i) ∧ (∑ i,∑ x,∑ y,(delta i x y)^2)=2*∑ i,(gap i)^2 ∧
      (col (row f)=row (col f) ↔ ∀ i,
        min (f i false false) (f i true true)≤max (f i false true) (f i true false) ∧
        min (f i false true) (f i true false)≤max (f i false false) (f i true true)) := by
  intro row col gap delta
  have both i : delta i false false=0 ∧ delta i true true=0 ∧ delta i false true=gap i ∧
      delta i true false= -gap i := by
    let a := f i false false; let b := f i false true
    let c := f i true false; let d := f i true true
    refine ⟨?_,?_,minimaxGap ..,?_⟩
    · change min (min a b) (min c d)-min (min a c) (min b d)=0; apply sub_eq_zero.mpr; ac_rfl
    · change max (max a b) (max c d)-max (max a c) (max b d)=0; apply sub_eq_zero.mpr; ac_rfl
    · have z := minimaxGap a c b d
      change max (min a b) (min c d)-min (max a c) (max b d)=_
      dsimp only [gap]; rw [min_comm c b,max_comm c b] at z; linarith only [z]
  refine ⟨both,?_,?_⟩
  · rw [mul_sum]; apply sum_congr rfl; intro i _
    simp only [Fintype.sum_bool,(both i).1,(both i).2.1,(both i).2.2.1,(both i).2.2.2]; ring
  · have zero i : gap i=0 ↔
        min (f i false false) (f i true true)≤max (f i false true) (f i true false) ∧
        min (f i false true) (f i true false)≤max (f i false false) (f i true true) := by
      dsimp only [gap]
      rw [max_eq_left_iff,max_le_iff,sub_nonpos,sub_nonpos]
    constructor
    · intro eq i; apply (zero i).mp; rw [←(both i).2.2.1]; dsimp only [delta]; rw [eq,sub_self]
    · intro ok; funext i x y; apply sub_eq_zero.mp; change delta i x y=0
      have z := (zero i).mpr (ok i); cases x <;> cases y <;> simp [both,z]

end BooleanCube

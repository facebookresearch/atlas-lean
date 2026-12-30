/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Recovering tolls of interval splits between ordered leaves -/

@[expose] public section
namespace SplitToll
open Finset

/-- **A routing bill adds edge tolls exactly at intervals separating the two queried leaves.**
A leaf outside the intervals anchors the readout. In an ordered parse, removing an
edge partitions the leaves; orient each split away from the anchor. Multiple edges
with the same oriented split contribute one aggregate toll.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered binary parses. The split measurement is local. Defined here. -/
def bill (E : Finset (Nat × Nat)) (w : Nat × Nat → Int) (i j : Nat) :=
  ∑ p ∈ E,if decide (p.1 ≤ i ∧ i ≤ p.2) != decide (p.1 ≤ j ∧ j ≤ p.2) then w p else 0

/-- **A mixed endpoint difference recovers every individual anchored interval toll.**
Use positive leaf indices inside the intervals and anchor zero outside. Subtracting
a pair bill from its two anchor bills gives twice the aggregate toll containing
both leaves. Differences at four neighboring endpoint pairs isolate one interval.
The result needs neither positivity nor nesting, so it also applies to candidate
edge menus that include intervals not used in the parse.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered leaves. The signed split inversion is local. Proved here. -/
theorem invert (E : Finset (Nat × Nat)) (valid : ∀ p ∈ E, 0 < p.1 ∧ p.1 ≤ p.2)
    (w : Nat × Nat → Int) :
    let joint := fun (v : Nat × Nat → Int) i j => bill E v 0 i+bill E v 0 j-bill E v i j
    (∀ l r,0<l → l≤r → joint w l r-joint w (l-1) r-joint w l (r+1)+joint w (l-1) (r+1)=
      if (l,r) ∈ E then 2*w (l,r) else 0) ∧
      ∀ v,bill E w=bill E v ↔ ∀ p ∈ E,w p=v p := by
  intro joint
  let contains := fun (v : Nat × Nat → Int) i j (p : Nat × Nat) =>
    if p.1 ≤ i ∧ j ≤ p.2 then 2*v p else 0
  have joint' v i j (ij : i≤j) : joint v i j=∑ p ∈ E,contains v i j p := by
    dsimp only [joint,bill]; rw [←sum_add_distrib,←sum_sub_distrib]; apply sum_congr rfl
    intro p m; have pos := (valid p m).1; dsimp only [contains]
    have anchor : ¬(p.1 ≤ 0 ∧ 0 ≤ p.2) := by omega
    have both : (p.1 ≤ i ∧ j ≤ p.2) ↔ (p.1 ≤ i ∧ i ≤ p.2) ∧ (p.1 ≤ j ∧ j ≤ p.2) := by omega
    by_cases a : p.1 ≤ i ∧ i ≤ p.2 <;> by_cases b : p.1 ≤ j ∧ j ≤ p.2 <;>
      simp only [both,anchor,a,b] <;> simp [two_mul] <;> omega
  have recover v l r (lp : 0<l) (lr : l≤r) :
      joint v l r-joint v (l-1) r-joint v l (r+1)+joint v (l-1) (r+1)=
        if (l,r) ∈ E then 2*v (l,r) else 0 := by
    rw [joint' _ _ _ lr,joint' _ _ _ (by omega),joint' _ _ _ (by omega),joint' _ _ _ (by omega),
      ←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    have term p : contains v l r p-contains v (l-1) r p-contains v l (r+1) p+
        contains v (l-1) (r+1) p=if p=(l,r) then 2*v p else 0 := by
      obtain ⟨x,y⟩ := p; dsimp only [contains]; split_ifs <;> simp_all <;> omega
    rw [sum_congr rfl (fun p _ => term p),sum_ite_eq']
  refine ⟨recover w,?_⟩; intro v; constructor
  · intro eq p m; obtain ⟨l,r⟩ := p; obtain ⟨pos,lr⟩ := valid (l,r) m
    have h := recover w l r pos lr; have e := recover v l r pos lr
    dsimp only [joint] at h e; rw [eq] at h; simp only [ite_eq_left m] at h e; omega
  · intro eq; funext i j; apply sum_congr rfl; intro p m; rw [eq p m]

end SplitToll

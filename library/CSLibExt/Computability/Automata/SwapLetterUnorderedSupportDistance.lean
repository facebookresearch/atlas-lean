/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-! # Minimum disagreement between registrations of named swap letters -/

@[expose] public section
namespace SwapRead
open Finset

/-- **For distinct endpoints a swap probe reports the unordered pair of renamed states moved by
the swap.** In general it returns the set of the two endpoint images. The names of the two
original states are known. Multiple separately priced probes may report the same pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic state transitions. The unordered observation is local. Defined here. -/
def report {I J : Type*} [DecidableEq I] (a b : J → I) (f : Equiv.Perm I) (j : J) : Finset I :=
  {f (a j),f (b j)}

/-- **Whenever a distinct registration exists (at least two states), a transposition witnesses
the cheapest loss of registration information.**
There are finitely many probes. Every probe has two distinct endpoints and a nonnegative integer
erasure price.
Against any fixed bijective registration, a distinct registration is affordable
exactly when some two-state set has affordable boundary: only probes with one
endpoint inside that pair and one outside must be lost. In fact every rival's
set of disagreements contains the entire disagreement set of a transposition
applied before the reference. This remains true at zero prices and with repeated
probes. No connectedness assumption is needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite-state actions. The weighted registration-distance result is local. Proved
here. -/
theorem boundary {I J : Type*} [DecidableEq I] [Fintype J] (a b : J → I)
    (edge : ∀ j, a j ≠ b j) (w : J → Nat) (f : Equiv.Perm I) :
    let hit := fun g j => report a b g j≠report a b f j
    let cut := fun (x y : I) j => ¬((a j=x ∨ a j=y) ↔ (b j=x ∨ b j=y))
    let price := fun (q : J → Bool) => ∑ j,if q j then w j else 0
    (∀ g,g≠f → ∃ x y,x≠y ∧ ∀ j,cut x y j → hit g j) ∧
      (∀ B,(∃ g,g≠f ∧ price (fun j => decide (hit g j))≤B) ↔
        ∃ x y,x≠y ∧ price (fun j => decide (cut x y j))≤B) := by
  classical
  intro hit cut price
  have small g (ng : g≠f) : ∃ x y,x≠y ∧ ∀ j,cut x y j → hit g j := by
    obtain ⟨x,nx⟩ : ∃ x,g x≠f x := by by_contra! all; exact ng (Equiv.ext all)
    let y:=f.symm (g x); have gy : g x=f y := (f.apply_symm_apply _).symm
    have ne : x≠y := fun e => nx (gy.trans (congrArg f e.symm))
    refine ⟨x,y,ne,?_⟩; intro j crossed equal; apply crossed
    have mem z : g z ∈ report a b g j ↔ z=a j ∨ z=b j := by simp [report]
    have mem' z : f z ∈ report a b f j ↔ z=a j ∨ z=b j := by simp [report]
    have e : (x=a j ∨ x=b j) ↔ (y=a j ∨ y=b j) := by rw [←mem,←mem',gy,equal]
    dsimp only [cut] at crossed; have h := edge j; grind
  refine ⟨small,?_⟩; intro B; constructor
  · rintro ⟨g,n,c⟩; obtain ⟨x,y,ne,p⟩ := small g n; refine ⟨x,y,ne,le_trans ?_ c⟩
    apply sum_le_sum; intro j _; dsimp; split_ifs <;> grind
  · rintro ⟨x,y,ne,c⟩; let g := (Equiv.swap x y).trans f
    have ng : g≠f := by
      intro e; have v := Equiv.congr_fun e x
      exact ne (f.injective (by simpa [g] using v)).symm
    refine ⟨g,ng,le_trans ?_ c⟩; apply sum_le_sum; intro j _
    have test : hit g j → cut x y j := by
      intro fail same; apply fail; change ((a j=x ∨ a j=y) ↔ (b j=x ∨ b j=y)) at same
      have h := edge j; dsimp [g,report]; ext z
      simp only [mem_insert,mem_singleton,Equiv.swap_apply_def]
      split_ifs <;> grind
    dsimp; split_ifs <;> grind

end SwapRead

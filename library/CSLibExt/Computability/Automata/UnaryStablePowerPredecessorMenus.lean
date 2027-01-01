/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Unary transitions with prescribed stable readings and entrance depths -/

@[expose] public section
namespace CoreDepth
open Finset Function

/-- **Two consecutive clocks record recurrent phases alongside exact first-entry depths.**
The phase tag is expressed at clock zero. A state is on the core exactly when it
is the embedded point of its phase. The depth records the first time on the core.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic word iteration. This observation model is local. Defined here. -/
def Fits {Q C : Type*} (put : C → Q) (tag : Q → C) (c : Equiv.Perm C) (D : Q → Nat)
    (k : Nat) (f : Q → Q) :=
  (∀ x,f^[k] x=put (c^[k] (tag x)) ∧ f^[k+1] x=put (c^[k+1] (tag x))) ∧
    ∀ x t,(f^[t] x=put (tag (f^[t] x)) ↔ D x ≤ t)

open scoped Classical in
/-- **Exact entrance depths turn the stable-power inverse into independent predecessor menus.**
On a finite state set assume $\mathrm{tag}\circ\mathrm{put}=\mathrm{id}$, depth zero exactly at
core representatives, and all depths at most $k$. A core state must follow the given permutation.
Any other state can point to any state one level nearer the core and one phase later. No cycle among transient
states can arise. The product of the menu sizes counts all labeled completions,
including zero when a transient parent does not exist.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unary runs. The classification and count are local. Proved here. -/
theorem census {Q C : Type*} [Fintype Q] (put : C → Q) (tag : Q → C) (c : Equiv.Perm C)
    (D : Q → Nat) (k : Nat) (section' : ∀ i, tag (put i) = i)
    (core : ∀ x, D x = 0 ↔ x = put (tag x)) (bound : ∀ x, D x ≤ k) :
    let M := fun x => if D x=0 then {put (c (tag x))} else
      univ.filter (fun y => D y+1=D x ∧ tag y=c (tag x))
    (∀ f,Fits put tag c D k f ↔ ∀ x,f x ∈ M x) ∧
      (univ.filter (Fits put tag c D k)).card=∏ x,(M x).card := by
  classical
  intro M
  have inj : Injective put := fun a b eq => by simpa only [section'] using congrArg tag eq
  have iff' f : Fits put tag c D k f ↔ ∀ x,f x ∈ M x := by
    constructor
    · rintro ⟨late,entry⟩; have phase x : tag (f x)=c (tag x) := by
        have e := (late (f x)).1.symm.trans ((iterate_succ_apply f k x).symm.trans (late x).2)
        exact c.injective.iterate k (inj e)
      intro x; by_cases z : D x=0
      · have hit := (entry x 1).2 (by omega); simp only [iterate_one] at hit
        simpa [M,z,phase] using hit
      · have next t : D (f x) ≤ t ↔ D x ≤ t+1 := by
          rw [←entry (f x) t,←entry x (t+1),iterate_succ_apply]
        have l := (next (D (f x))).1 le_rfl; have r := (next (D x-1)).2 (by omega)
        simp only [M,ite_eq_right z,mem_filter,mem_univ,true_and]; exact ⟨by omega,phase x⟩
    · intro legal
      have one x : D (f x)=D x-1 ∧ tag (f x)=c (tag x) := by
        have m := legal x; by_cases z : D x=0
        · simp only [M,ite_eq_left z,mem_singleton] at m; rw [m,section',z]
          simp only [Nat.zero_sub]; exact ⟨(core _).2 (by rw [section']),trivial⟩
        · obtain ⟨e,p⟩ : D (f x)+1=D x ∧ tag (f x)=c (tag x) := by simpa [M,z] using m
          exact ⟨by omega,p⟩
      have iter t x : D (f^[t] x)=D x-t ∧ tag (f^[t] x)=c^[t] (tag x) := by
        induction t generalizing x with
        | zero => simp
        | succ t ih => rw [iterate_succ_apply,iterate_succ_apply]; have p := ih (f x)
                       rw [(one x).1,(one x).2] at p; exact ⟨by omega,p.2⟩
      have arrive t x (h : D x ≤ t) : f^[t] x=put (c^[t] (tag x)) := by
        obtain ⟨d,p⟩ := iter t x; have e := (core _).1 (d.trans (Nat.sub_eq_zero_of_le h))
        rwa [p] at e
      refine ⟨fun x => ⟨arrive k x (bound x),arrive _ x (by have := bound x; omega)⟩,?_⟩
      intro x t; rw [←core,(iter t x).1,Nat.sub_eq_zero_iff_le]
  refine ⟨iff',?_⟩; rw [←Fintype.card_piFinset]; apply congrArg Finset.card; ext f
  simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,iff']

end CoreDepth

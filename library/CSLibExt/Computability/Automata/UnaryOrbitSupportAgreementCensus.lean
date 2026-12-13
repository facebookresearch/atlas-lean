/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.Pi
public import MathlibExt.Dynamics.Preperiodic
import Mathlib.Tactic

/-! # Counting unary successor tables consistent with named orbit supports -/

@[expose] public section
namespace OrbitCensus
open Finset

/-- **A support report retains a visited name but forgets every arrival time.**
Starting at x, record whether a unary successor visits y at any natural tick,
including time zero. No finiteness is needed to form an individual report.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unary state transitions. The support-only observation is local. Defined here. -/
abbrev see {I : Type*} (f : I → I) (x y : I) := y ∈ Function.forwardOrbit f x

private theorem trans {I : Type*} {f : I → I} {x y z : I} (h : see f x y) (t : see f y z) :
    see f x z := by
  obtain ⟨a,rfl⟩:=h; obtain ⟨b,rfl⟩:=t; exact ⟨b+a,Function.iterate_add_apply ..⟩
private theorem once {I : Type*} (f : I → I) (x : I) : see f x (f x) := ⟨1,rfl⟩
private theorem tail {I : Type*} {f : I → I} {x y : I} (h : see f x y) (ne : x ≠ y) :
    see f (f x) y := by
  obtain ⟨k,e⟩:=h; cases k with
  | zero => exact False.elim (ne e)
  | succ k => exact ⟨k,(Function.iterate_succ_apply ..).symm.trans e⟩
private theorem follow {I : Type*} {f g : I → I} (once : ∀ x, see f x (g x)) {x y : I}
    (h : see g x y) : see f x y := by
  obtain ⟨k,rfl⟩ := Function.mem_forwardOrbit.mp h; clear h; induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact trans ih (once _)

/-- **Orbit supports distinguish transient successors from free cycle entries.**
The complete support is supplied at every named starting state. On an original
cycle, each competing step must remain in the old support, and repeated competing
steps must cover that whole support. At any transient start the old and new
immediate successors must be mutually reachable under the original table.
Consequently a row entering a transient successor is fixed; a row entering a
cycle may instead target any name on that cycle. These simultaneous conditions
are both necessary and sufficient, including singleton cycles and infinite
transient chains. No particular arrival times or repeated-visit counts survive.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
successor paths. The exact fiber of unordered supports is local. Proved here. -/
theorem rows {I : Type*} (f g : I → I) :
    (∀ x y, see f x y ↔ see g x y) ↔
      (∀ x, see f (f x) x → see f x (g x) ∧ ∀ y, see f x y → see g x y) ∧
      ∀ x, ¬see f (f x) x → see f (f x) (g x) ∧ see f (g x) (f x) := by
  constructor
  · intro eq; refine ⟨fun x _ => ⟨(eq ..).2 (once g x),fun y => (eq x y).1⟩,?_⟩
    intro x outside; have different : x ≠ f x := by intro e; exact outside ⟨0,e.symm⟩
    have ne : x ≠ g x := by
      intro e
      obtain ⟨k,m⟩ := Function.mem_forwardOrbit.mp ((eq ..).1 (once f x))
      rw [Function.iterate_fixed e.symm] at m
      exact different m
    exact ⟨tail ((eq ..).2 (once g x)) ne,(eq ..).2 (tail ((eq ..).1 (once f x)) different)⟩
  · rintro ⟨cyclic,stem⟩
    have a x : see f x (g x) := by
      by_cases c : see f (f x) x; · exact (cyclic x c).1
      exact trans (once f x) (stem x c).1
    have b x : see g x (f x) := by
      by_cases c : see f (f x) x; · exact (cyclic x c).2 _ (once f x)
      obtain ⟨h,k⟩:=stem x c; by_cases equal : g x=f x; · exact equal ▸ once g x
      have closed:=trans (tail k equal) h
      exact trans (once g x) ((cyclic (g x) closed).2 _ k)
    exact fun _ _ => ⟨follow b,follow a⟩

private theorem stable {I : Type*} (f : I → I) (S : Set I) (closed : ∀ a ∈ S, f a ∈ S)
    {x y : I} (mem : x ∈ S) (h : see f x y) : y ∈ S := by
  obtain ⟨k,rfl⟩ := Function.mem_forwardOrbit.mp h; clear h; induction k with
  | zero => exact mem
  | succ k ih => rw [Function.iterate_succ_apply']; exact closed _ ih

/-- **A finite marked-row census factors through closed cuts without enumerating rival runs.**
On finitely many named states, give an arbitrary finite menu of allowed outputs
for each row. Thus rows may be forced to agree, forced to disagree, or left
unread. Count the tables in those menus having precisely the original orbit
support at every start. Use all state subsets that the original table can exit.
For any chosen family of these cuts, a row may target only its old support and
must remain inside every chosen cut containing its start. Multiply these local
numbers, and add the products with sign minus for an odd-sized family. The
integer sum is the exact number of actual competing tables, even for empty
menus and without distinguishing multiple visits to the same state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic successor rows. The menu-sensitive census is local. Proved here. -/
theorem census {I : Type*} [Fintype I] [DecidableEq I] (f : I → I) (menu : I → Finset I) :
    open Classical in
    let cuts := univ.filter (fun S : Finset I => ∃ x ∈ S, f x ∉ S)
    let choices := fun (C : Finset (Finset I)) x => (menu x).filter
      (fun y => see f x y ∧ ∀ S ∈ C, x ∈ S → y ∈ S)
    ((univ.filter (fun g : I → I => (∀ x,g x ∈ menu x) ∧ ∀ x y,see f x y ↔ see g x y)).card : ℤ) =
      ∑ C ∈ cuts.powerset, (-1:ℤ)^C.card * ∏ x,((choices C x).card:ℤ) := by
  classical
  intro cuts choices
  let ok:=fun g : I → I => ∀ x,g x ∈ menu x ∧ see f x (g x)
  let close:=fun (g : I → I) (S : Finset I) => ∀ x ∈ S, g x ∈ S
  let banned:=fun S : Finset I => univ.filter (fun g : I → I => close g S)
  have test (g : I → I) : ((∀ x,g x ∈ menu x) ∧ ∀ x y,see f x y ↔ see g x y) ↔
      ok g ∧ ∀ S ∈ cuts,¬close g S := by
    constructor
    · rintro ⟨m,h⟩; refine ⟨fun x => ⟨m x,(h ..).2 (once g x)⟩,?_⟩
      intro S sm cl; obtain ⟨x,xm,off⟩:=(mem_filter.mp sm).2
      exact off (stable g (S:Set I) cl xm ((h ..).1 (once f x)))
    · rintro ⟨m,h⟩; refine ⟨fun x => (m x).1,?_⟩; intro x y
      refine ⟨?_,follow (fun i => (m i).2)⟩; apply follow; intro i
      let S:=univ.filter (see g i); have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _,0,rfl⟩
      by_contra bad; have miss : f i ∉ S := fun k => bad (mem_filter.mp k).2
      apply h S (mem_filter.mpr ⟨mem_univ _,i,mem,miss⟩); intro a am
      exact mem_filter.mpr ⟨mem_univ _,trans (mem_filter.mp am).2 (once g a)⟩
  let w:=fun g : I → I => if ok g then (1:ℤ) else 0
  have left : (univ.filter (fun g : I → I => (∀ x,g x ∈ menu x) ∧
      ∀ x y,see f x y ↔ see g x y)).card=
      (∑ g ∈ cuts.inf (fun S => (banned S)ᶜ),w g) := by
    dsimp [w]; rw [sum_boole]; congr 2; ext g
    simp [test,banned,Finset.mem_inf,and_comm,-Function.mem_forwardOrbit]
  rw [left,inclusion_exclusion_sum_inf_compl]; apply sum_congr rfl; intro C _
  change (-1:ℤ)^C.card*(∑ g ∈ C.inf banned,w g)=_
  congr 1; dsimp [w]; rw [sum_boole]; norm_cast
  have eq : (C.inf banned).filter ok=Fintype.piFinset (choices C) := by
    ext g; simp only [mem_filter,mem_inf,mem_univ,true_and,Fintype.mem_piFinset,
      ok,banned,close,choices]
    constructor
    · rintro ⟨cl,allowed⟩ a; exact ⟨(allowed a).1,(allowed a).2,fun S sm am => cl S sm a am⟩
    · intro allowed; exact ⟨fun S sm a am => (allowed a).2.2 S sm am,
        fun a => ⟨(allowed a).1,(allowed a).2.1⟩⟩
  rw [eq,Fintype.card_piFinset]

end OrbitCensus

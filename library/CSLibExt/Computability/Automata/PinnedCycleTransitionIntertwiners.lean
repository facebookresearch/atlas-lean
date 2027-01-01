/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.Iterate
public import CSLibExt.Computability.Automata.Register.DistanceExamples
import Mathlib.Tactic

/-! # Pinned maps between deterministic clocks -/

@[expose] public section
namespace CycleLift
open Finset Function

/-- **The source clock advances one position and wraps at the end of each named cycle.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic single-letter transitions. We abbreviate `Cslib.Automata.Register.finSuccMod`. -/
abbrev next {n : Nat} (j : Fin n) : Fin n := Cslib.Automata.Register.finSuccMod j

/-- **A lift chooses allowed target states and sends every source clock edge to a target step.**
No injectivity is assumed. Pins may prescribe an arbitrary finite subset at each
source site (any subset when $Q$ is finite).

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic state transitions. The menu constraints are local. Defined here. -/
def Fits {I Q : Type*} (n : I → Nat) (f : Q → Q) (menu : (i : I) → Fin (n i) → Finset Q)
    (g : (i : I) → Fin (n i) → Q) := ∀ i j,g i j ∈ menu i j ∧ g i (next j)=f (g i j)

open scoped Classical in
/-- **Independent returning seeds parametrize and count every pinned intertwining table.**
In each positive-length cycle keep exactly the target states returning after one
full turn and meeting every positional pin along their orbit. Reading the selected
seed at successive times reconstructs the entire map. The existence criterion and
product count include multiple components mapping into the same target orbit.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic transitions. The pinned orbit count is local. Proved here. -/
theorem census {I Q : Type*} [Fintype I] [Fintype Q] (n : I → Nat) (pos : ∀ i, 0 < n i)
    (f : Q → Q) (menu : (i : I) → Fin (n i) → Finset Q) :
    let seeds := fun i =>
      univ.filter (fun x => f^[n i] x=x ∧ ∀ j : Fin (n i),f^[j.val] x ∈ menu i j)
    let W := {g : (i : I) → Fin (n i) → Q // Fits n f menu g}
    Nonempty (W ≃ ((i : I) → ↥(seeds i))) ∧
      Fintype.card W=(∏ i,(seeds i).card) ∧ (Nonempty W ↔ ∀ i,(seeds i).Nonempty) := by
  classical
  intro seeds W
  let z (i : I) : Fin (n i) := ⟨0,pos i⟩
  have orbit (g : W) (i) (j : Fin (n i)) : g.val i j=f^[j.val] (g.val i (z i)) := by
    obtain ⟨k,hk⟩ := j; induction k with
    | zero => rfl
    | succ k ih =>
      let t : Fin (n i) := ⟨k,by omega⟩
      have nt : next t=⟨k+1,hk⟩ := by
        exact Fin.ext (Nat.mod_eq_of_lt hk)
      rw [←nt,(g.property i t).2,nt]; change f (g.val i ⟨k,_⟩)=f^[k+1] (g.val i (z i))
      rw [Function.iterate_succ_apply',ih]
  have legal (g : W) (i) : g.val i (z i) ∈ seeds i := by
    refine mem_filter.mpr ⟨mem_univ _,?_,fun j => by rw [←orbit g i j]; exact (g.property ..).1⟩
    let last : Fin (n i) := ⟨n i-1,by have := pos i; omega⟩
    have len : last.val+1=n i := by dsimp [last]; have := pos i; omega
    have wrap : next last=z i := by
      apply Fin.ext
      change (last.val + 1) % n i = 0
      rw [len, Nat.mod_self]
    have edge := (g.property i last).2; rw [wrap,orbit g i last] at edge
    exact (show f^[last.val+1] (g.val i (z i))=g.val i (z i) by
      rw [Function.iterate_succ_apply']; exact edge.symm) |> (len ▸ ·)
  let enc (g : W) (i) : seeds i := ⟨g.val i (z i),legal g i⟩
  let dec (v : (i : I) → seeds i) : W := ⟨fun i j => f^[j.val] (v i).val,by
    intro i j; have ⟨back,pin⟩ := (mem_filter.mp (v i).property).2
    refine ⟨pin j,?_⟩; by_cases h : j.val+1 < n i
    · have step : (next j).val = j.val + 1 := Nat.mod_eq_of_lt h
      simpa only [step] using Function.iterate_succ_apply' f j.val (v i).val
    · have e : j.val+1=n i := by omega
      have wrap : (next j).val = 0 := by
        change (j.val + 1) % n i = 0
        rw [e, Nat.mod_self]
      simp only [wrap,iterate_zero,id_eq]
      rw [←Function.iterate_succ_apply' f j.val (v i).val,Nat.succ_eq_add_one,e,back]⟩
  let E : W ≃ ((i : I) → seeds i) := ⟨enc,dec,
    fun g => Subtype.ext (by funext i j; exact (orbit g i j).symm),
    fun v => by funext i; apply Subtype.ext; rfl⟩
  refine ⟨⟨E⟩,?_,⟨fun ⟨g⟩ i => ⟨_,legal g i⟩,?_⟩⟩
  · rw [Fintype.card_congr E,Fintype.card_pi]; simp
  · intro exists'; exact ⟨dec (fun i => ⟨(exists' i).choose,(exists' i).choose_spec⟩)⟩

end CycleLift

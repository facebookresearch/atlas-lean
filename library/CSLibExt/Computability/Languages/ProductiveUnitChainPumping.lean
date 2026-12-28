/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # A pumping threshold for initial strings of unit productions -/

@[expose] public section
namespace UnitDetour

/-- **Record a chain of actual unit productions by listing their successive targets.**
The initial variable is separate. A zero-step chain ends at that same variable, while
each additional entry must be obtainable by a rule with precisely one nonterminal on
the right and no terminals. Rule membership is in the original grammar.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, eliminating unit productions, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
unit-transition part of the normal-form conversion. -/
def path {T : Type*} (g : ContextFreeGrammar T) : g.NT → List g.NT → g.NT → Prop
  | a,[],b => a=b
  | a,c::s,b => (⟨a,[Symbol.nonterminal c]⟩ : ContextFreeRule T g.NT) ∈ g.rules ∧ path g c s b

/-- **A successful unit chain as long as the state count is equivalent to unbounded length.**
Success here means stopping at an exit in a prescribed set of variables. The pump is a
reachable nonempty unit loop with a continuation to such an exit. Iterations of the loop
can be taken independently of that fixed continuation. This is not a criterion for an
infinite terminal language or for ambiguity outside the initial unit segment.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, eliminating unit productions, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source removes
cycles among mutually unit-reachable variables. This length threshold and the productive-loop
characterization are proved for the original rules. -/
theorem pump {T : Type*} (g : ContextFreeGrammar T) [Fintype g.NT] (a : g.NT) (exit : Set g.NT) :
    let long := fun n => ∃ s e, e ∈ exit ∧ n≤s.length ∧ path g a s e
    let loop := ∃ p c u v e, e ∈ exit ∧ path g a p c ∧ u≠[] ∧ path g c u c ∧ path g c v e
    (long (Fintype.card g.NT) ↔ loop) ∧ (loop ↔ ∀ n, long n) := by
  classical
  have splitAt (p q b : g.NT) (s v : List g.NT) : path g p (s++b::v) q ↔
      path g p (s++[b]) b ∧ path g b v q := by
    induction s generalizing p with
    | nil => simp [path]
    | cons x s ih => simp [path,ih,and_assoc]
  have extract (p q : g.NT) (s : List g.NT) (run : path g p s q) (bad : ¬(p::s).Nodup) :
      ∃ pre c u v, path g p pre c ∧ u≠[] ∧ path g c u c ∧ path g c v q := by
    induction s generalizing p with
    | nil => simp at bad
    | cons b s ih =>
      by_cases appears : p ∈ b::s
      · obtain ⟨u,v,eq⟩ := List.append_of_mem appears
        rw [eq] at run; obtain ⟨cycle,rest⟩ := (splitAt ..).1 run
        exact ⟨[],p,u++[p],v,rfl,by simp,cycle,rest⟩
      · have sub : ¬(b::s).Nodup := by simpa [appears] using bad
        obtain ⟨pre,c,u,v,h,nu,cy,re⟩ := ih b run.2 sub
        exact ⟨b::pre,c,u,v,⟨run.1,h⟩,nu,cy,re⟩
  have append (p c q : g.NT) (s v : List g.NT) (l : path g p s c) (r : path g c v q) :
      path g p (s++v) q := by
    induction s generalizing p with
    | nil => exact l ▸ r
    | cons b s ih => exact ⟨l.1,ih b l.2⟩
  intro long loop
  have fromLong (h : long (Fintype.card g.NT)) : loop := by
    obtain ⟨s,e,he,le,run⟩ := h
    have bad : ¬(a::s).Nodup := by intro dn; have bound := dn.length_le_card; simp at bound; omega
    obtain ⟨p,c,u,v,ac,nu,cy,ce⟩ := extract a e s run bad
    exact ⟨p,c,u,v,e,he,ac,nu,cy,ce⟩
  have many (h : loop) (n : Nat) : long n := by
    obtain ⟨p,c,u,v,e,he,ac,nu,cy,ce⟩ := h
    have reps (k : Nat) : ∃ s, k≤s.length ∧ path g c s c := by
      induction k with
      | zero => exact ⟨[],le_rfl,rfl⟩
      | succ k ih => obtain ⟨s,hs,h⟩ := ih; have pos := List.length_pos_iff.mpr nu
                     exact ⟨u++s,by simp; omega,append c c c u s cy h⟩
    obtain ⟨s,sz,rep⟩ := reps n
    exact ⟨p++(s++v),e,he,by simp; omega,append a c e p _ ac (append c c e s v rep ce)⟩
  exact ⟨⟨fromLong,fun h => many h _⟩,⟨many,fun h => fromLong (h _)⟩⟩

end UnitDetour

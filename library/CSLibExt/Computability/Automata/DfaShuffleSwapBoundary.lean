/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import all Init.Data.List.BasicAux

/-! # The verdict-changing swap boundary of a shuffle grid -/

@[expose] public section
namespace ShuffleEdge
open Relation

/- `List.partitionMap id` keeps each tag separately and in its original order. -/
private theorem split {A : Type*} (s : List (Sum A A)) :
    s.partitionMap id = (s.filterMap Sum.getLeft?,s.filterMap Sum.getRight?) := by
  have go (l : List (Sum A A)) (u v : Array A) : List.partitionMap.go id l u v =
      (u.toList++l.filterMap Sum.getLeft?,v.toList++l.filterMap Sum.getRight?) := by
    induction l generalizing u v with
    | nil => simp [List.partitionMap.go]
    | cons z l ih =>
      cases z <;> simp [List.partitionMap.go,ih,List.filterMap_cons,Sum.getLeft?,Sum.getRight?]
  exact (go s #[] #[]).trans (by simp)

/-- **One oriented diamond moves a left event just ahead of an adjacent right event.**
The surrounding tagged prefix and suffix stay fixed. No event order within either source
is changed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Lecture 3, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the order of a word. Defined here. -/
inductive Swap {A : Type*} : List (Sum A A) → List (Sum A A) → Prop where
  | step (p s : List (Sum A A)) (a b : A) : Swap (p++.inr b::.inl a::s) (p++.inl a::.inr b::s)

/-- **Some two interleavings disagree exactly when some reachable grid diamond changes the
verdict.** All schedules here have the two prescribed projections, read off by
`List.partitionMap id`: equal letters from different streams remain distinguishable as schedule
events. At a diamond one common prefix reaches a state, the two pending letters act in opposite
orders, and the same scheduled suffix tests the resulting states. This need not be a global
commutation law: other prefixes or suffixes may not occur in this grid.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Lecture 3, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic evaluation and subsequences. Proved here. -/
theorem boundary {A Q : Type*} (M : DFA A Q) (x y : List A) :
    let letters := List.map (Sum.elim (id : A → A) id)
    let ok := fun s => List.partitionMap id s=(x,y)
    let verdict := fun s => M.eval (letters s) ∈ M.accept
    (∀ s t,ok s → ok t → (verdict s ↔ verdict t)) ↔
      ∀ p a b u,ok (p++.inr b::.inl a::u) →
        (M.evalFrom (M.step (M.step (M.eval (letters p)) b) a) (letters u) ∈ M.accept ↔
         M.evalFrom (M.step (M.step (M.eval (letters p)) a) b) (letters u) ∈ M.accept) := by
  intro letters ok verdict
  let view (s : List (Sum A A)) := (s.filterMap Sum.getLeft?,s.filterMap Sum.getRight?)
  let canon (s : List (Sum A A)) := (view s).1.map Sum.inl++(view s).2.map Sum.inr
  have keep {s t : List (Sum A A)} (z : Swap s t) :
      List.partitionMap id s=List.partitionMap id t := by
    cases z; simp [split,List.filterMap_append,List.filterMap_cons,Sum.getLeft?,Sum.getRight?]
  have prependStep (tag : Sum A A) {s t : List (Sum A A)} (p : ReflTransGen Swap s t) :
      ReflTransGen Swap (tag::s) (tag::t) := by
    induction p with
    | refl => exact .refl
    | tail _ h ih => apply ih.tail; cases h with | step p u a b => exact .step (tag::p) u a b
  have slide (l : List A) (b : A) (r : List (Sum A A)) :
      ReflTransGen Swap (.inr b::(l.map Sum.inl++r)) (l.map Sum.inl++.inr b::r) := by
    induction l with
    | nil => exact .refl
    | cons a t ih =>
      exact (ReflTransGen.single (Swap.step [] (t.map Sum.inl++r) a b)).trans (prependStep _ ih)
  have path (s : List (Sum A A)) : ReflTransGen Swap s (canon s) := by
    induction s with
    | nil => exact .refl
    | cons a s ih => cases a with
      | inl a => exact prependStep (.inl a) ih
      | inr b => exact (prependStep (.inr b) ih).trans (slide (view s).1 b ((view s).2.map Sum.inr))
  have run (p : List (Sum A A)) (b a : A) (u : List (Sum A A)) :
      verdict (p++.inr b::.inl a::u) ↔
        M.evalFrom (M.step (M.step (M.eval (letters p)) b) a) (letters u) ∈ M.accept := by
    simp [verdict,letters,DFA.eval,DFA.evalFrom_of_append,DFA.evalFrom_cons]
  have other (p : List (Sum A A)) (b a : A) (u : List (Sum A A)) :
      verdict (p++.inl a::.inr b::u) ↔
        M.evalFrom (M.step (M.step (M.eval (letters p)) a) b) (letters u) ∈ M.accept := by
    simp [verdict,letters,DFA.eval,DFA.evalFrom_of_append,DFA.evalFrom_cons]
  constructor
  · intro all p a b u h
    have v := all _ _ h ((keep (Swap.step p u a b)).symm.trans h)
    exact (run ..).symm.trans (v.trans (other ..))
  · intro localTest; have along {s t} (h : ReflTransGen Swap s t) (v : ok s) :
        ok t ∧ (verdict s ↔ verdict t) := by
      induction h with
      | refl => exact ⟨v,Iff.rfl⟩
      | tail _ e ih => obtain ⟨valid,eq⟩ := ih; cases e with
                       | step p u a b =>
                         refine ⟨(keep (Swap.step p u a b)).symm.trans valid,eq.trans ?_⟩
                         exact (run ..).trans ((localTest p a b u valid).trans (other ..).symm)
    intro s t vs vt
    have eq : view s=view t := (split s).symm.trans ((vs.trans vt.symm).trans (split t))
    have e : canon s=canon t := by simp [canon,eq]
    exact (along (path s) vs).2.trans (e ▸ (along (path t) vt).2.symm)

/-- **An explicit cut census weights each tested diamond by its reachable-prefix multiplicity.**
For a fixed grid cut, supply the tagged contexts allowed on each side. More generally
the two indexed pools can contain arbitrary contexts. Repeated spellings at
different indices count separately. For each prefix state, multiply the number of prefixes
ending there by the number of permitted suffixes exposing a verdict change.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Lecture 3, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
deterministic word evaluation. Proved here. -/
theorem cutCount {A Q I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (pre : I → List (Sum A A))
    (post : J → List (Sum A A)) (a b : A) :
    let letters := List.map (Sum.elim (id : A → A) id)
    let hit := fun q j =>
      decide (M.evalFrom (M.step (M.step q b) a) (letters (post j)) ∈ M.accept) !=
      decide (M.evalFrom (M.step (M.step q a) b) (letters (post j)) ∈ M.accept)
    let accepted := fun s => decide (M.eval (letters s) ∈ M.accept)
    (Finset.univ.filter (fun z : I × J =>
      accepted (pre z.1++.inr b::.inl a::post z.2)≠
        accepted (pre z.1++.inl a::.inr b::post z.2))).card=
      ∑ q : Q,(Finset.univ.filter (fun i => M.eval (letters (pre i))=q)).card*
        (Finset.univ.filter (fun j => hit q j)).card := by
  classical
  intro letters hit accepted
  let endAt (i : I) := M.eval (letters (pre i))
  have e (i j) :
      (accepted (pre i++.inr b::.inl a::post j)≠accepted (pre i++.inl a::.inr b::post j)) ↔
      hit (endAt i) j=true := by simp [endAt,hit,accepted,letters,DFA.eval,DFA.evalFrom_of_append,
        DFA.evalFrom_cons]
  let cost (q : Q) := (Finset.univ.filter (fun j => hit q j)).card
  calc
    _ = ∑ i : I,cost (endAt i) := by
      rw [Finset.card_filter,Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro i _
      simp only [e,Finset.sum_boole,Nat.cast_id,cost]
    _ = _ := by
      rw [←Finset.sum_fiberwise Finset.univ endAt (fun i => cost (endAt i))]
      apply Finset.sum_congr rfl; intro q _
      calc _ = ∑ _i ∈ Finset.univ.filter (fun i => endAt i=q),cost q := by
             apply Finset.sum_congr rfl; intro i im; rw [(Finset.mem_filter.mp im).2]
           _ = _ := by simp [endAt,cost]

end ShuffleEdge

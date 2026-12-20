/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Multiplicity of runs through a cut in a nondeterministic word -/

@[expose] public section
namespace RunSlice

/-- **Count state-sequence runs between two states on a fixed word.**
For a nonempty input, choose a successor at the first letter and add its possible tails.
On the empty input a state reaches itself by exactly one run. The transition sets have
no parallel-edge multiplicities and there are no silent steps.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§§4.1–4.2, computation paths of nondeterministic automata, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source presents
acceptance as existence of a path. This counts those paths. -/
def paths {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : NFA A Q)
    [∀ q a, DecidablePred (· ∈ M.step q a)] : List A → Q → Q → Nat
  | [],p,q => if p=q then 1 else 0
  | a::w,p,q => ∑ s, if s ∈ M.step p a then paths M w s q else 0

/-- **A cut's state multiplicities add to the same end-to-end count for every cut.**
Fix states $p$ and $q$ of an NFA, which need not be start or accepting states, and split an
input word as $uv$. The weight of a state $s$ is the number of runs from $p$ to $s$ on $u$ times
the number of runs from $s$ to $q$ on $v$. The number of runs from $p$ to $q$ on $uv$ is the sum
of all the weights. The weight of $s$ is positive exactly when $s$ is reachable from $p$ on $u$
and $q$ is reachable from $s$ on $v$. When there is exactly one run from $p$ to $q$ on $uv$, one
state has weight one and every other state has weight zero. Here the number of runs is the
count defined above.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§§4.1–4.2, computation paths of nondeterministic automata, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This refines the
lecture's nondeterministic path interpretation to finite counts by intermediate state. The
endpoints are fixed, not all possible starts and finals at once. -/
theorem factor {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : NFA A Q)
    [∀ q a, DecidablePred (· ∈ M.step q a)] (p q : Q) (u v : List A) :
    let weight := fun s => paths M u p s*paths M v s q
    paths M (u++v) p q=(∑ s, weight s) ∧
    (∀ s, 0<weight s ↔ s ∈ M.evalFrom {p} u ∧ q ∈ M.evalFrom {s} v) ∧
    (paths M (u++v) p q=1 → ∃ s, weight s=1 ∧ ∀ t, t≠s → weight t=0) := by
  classical
  have positive (w : List A) (x y : Q) : 0<paths M w x y ↔ y ∈ M.evalFrom {x} w := by
    induction w generalizing x with
    | nil => by_cases e : y=x <;> simp_all [paths,eq_comm]
    | cons a w ih =>
      rw [NFA.evalFrom_cons,NFA.stepSet_singleton,NFA.mem_evalFrom_iff_exists]
      simp [paths,Finset.sum_pos_iff_of_nonneg]; grind
  have law (w : List A) (x : Q) : paths M (w++v) x q=∑ s, paths M w x s*paths M v s q := by
    induction w generalizing x with
    | nil => simp [paths,ite_mul]
    | cons a w ih =>
      simp only [List.cons_append,paths,ih,Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _; split <;> simp_all
  intro weight; refine ⟨law ..,?_,?_⟩
  · intro s; change 0<_*_ ↔ _; rw [←positive,←positive]; constructor
    · intro h; by_contra! neg; grind
    · rintro ⟨a,b⟩; exact Nat.mul_pos a b
  intro eq; have sum : (∑ s,weight s)=1 := (law ..).symm.trans eq
  have pos : ∃ s, 0<weight s := by by_contra! h; simp_all
  obtain ⟨s,hs⟩ := pos
  have bound (a : Q) : weight a≤∑ j, weight j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have one : weight s=1 := by have := bound s; omega
  refine ⟨s,one,?_⟩; intro t ne
  have le := Finset.sum_le_sum_of_subset_of_nonneg (s:={s,t}) (t:=Finset.univ)
    (Finset.subset_univ _)
    (fun i _ _ => Nat.zero_le (weight i))
  simp [Ne.symm ne,one,sum] at le; omega

end RunSlice

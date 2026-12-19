/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Prefixes with a prescribed extension length

Write `R k` for the pairs of DFA states connected by some word of length `k`. Splitting a
word gives `R (i + j) = Relation.Comp (R i) (R j)`. To read a prefix, the new DFA tracks
its actual state and updates one or two such relations, never storing the prefix length.
-/

namespace Language

variable {α : Type*} {σ : Type} (M : DFA α σ)

private def reach (k : ℕ) (p q : σ) : Prop :=
  ∃ y : List α, y.length = k ∧ M.evalFrom p y = q

private theorem reach_add (i j : ℕ) :
    reach M (i + j) = Relation.Comp (reach M i) (reach M j) := by
  funext p q
  apply propext
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨M.evalFrom p (y.take i), ⟨y.take i, by simp [hy], rfl⟩, y.drop i, by simp [hy], ?_⟩
    rw [← DFA.evalFrom_of_append, List.take_append_drop]
  · rintro ⟨s, ⟨u, hu, rfl⟩, v, hv, rfl⟩
    exact ⟨u ++ v, by simp [hu, hv], M.evalFrom_of_append p u v⟩

-- `table n` is the invariant, not a counter in the automaton. Only `next` is used on input.
private theorem regular_of_table [Finite σ] {τ : Type} [Finite τ] (f : ℕ → ℕ)
    (table : ℕ → τ) (next : τ → τ) (out : τ → σ → σ → Prop)
    (step : ∀ n, next (table n) = table (n + 1)) (readout : ∀ n, out (table n) = reach M (f n)) :
    IsRegular ({x | ∃ y : List α, x ++ y ∈ M.accepts ∧ y.length = f x.length} : Language α) := by
  let D : DFA α (σ × τ) := {
    start := (M.start, table 0)
    step := fun (q, t) a => (M.step q a, next t)
    accept := {s | ∃ q ∈ M.accept, out s.2 s.1 q} }
  have run (x : List α) : D.eval x = (M.eval x, table x.length) := by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x a ih =>
      rw [DFA.eval_append_singleton, ih, DFA.eval_append_singleton]
      simp [D, step]
  refine ⟨σ × τ, Fintype.ofFinite _, D, ?_⟩
  ext x
  rw [DFA.mem_accepts, run]
  change (∃ q ∈ M.accept, out (table x.length) (M.eval x) q) ↔ _
  rw [readout]
  constructor
  · rintro ⟨q, hq, y, hy, rfl⟩
    exact ⟨y, by simpa only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] using hq, hy⟩
  · rintro ⟨y, hxy, hy⟩
    exact ⟨_, (M.mem_accepts.mp hxy), y, hy, (M.evalFrom_of_append M.start x y).symm⟩

/-- **Prefixes admitting a square-length extension form a regular language.** If $L$ is regular,
then so is the set of words $x$ for which some word $y$ of length $|x|^2$ satisfies $xy\in L$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 9(a), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity when the extension has length $|x|^2$. The finite-state relation
construction for arbitrary alphabets is proved here. -/
public theorem IsRegular.squareLengthExtension {L : Language α} (hL : L.IsRegular) :
    IsRegular ({x | ∃ y : List α, x ++ y ∈ L ∧ y.length = x.length ^ 2} : Language α) := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  refine regular_of_table M (fun n => n ^ 2) (fun n => (reach M (n ^ 2), reach M (2 * n + 1)))
    (fun (r, d) => (Relation.Comp r d, Relation.Comp d (reach M 2))) Prod.fst ?_ (fun _ => rfl)
  intro n
  dsimp only
  rw [← reach_add, ← reach_add, show n ^ 2 + (2 * n + 1) = (n + 1) ^ 2 by ring,
    show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega]

/-- **Prefixes admitting an exponential-length extension form a regular language.** If $L$ is
regular, then so is the set of words $x$ extendible into $L$ by a word of length $2^{|x|}$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 9(b), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity when the extension has length $2^{|x|}$. The finite-state
relation construction for arbitrary alphabets is proved here. -/
public theorem IsRegular.expLengthExtension {L : Language α} (hL : L.IsRegular) :
    IsRegular ({x | ∃ y : List α, x ++ y ∈ L ∧ y.length = 2 ^ x.length} : Language α) := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  refine regular_of_table M (fun n => 2 ^ n) (fun n => reach M (2 ^ n))
    (fun r => Relation.Comp r r) id ?_ (fun _ => rfl)
  intro n
  simp only [pow_succ, mul_two, reach_add]

/-- **Prefixes admitting a Fibonacci-length extension form a regular language.** If $L$ is
regular, then so is the set of words $x$ extendible into $L$ by a word of length $F_{|x|}$,
where $F_0=0$ and $F_1=1$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 9(c), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity when the extension has length $F_{|x|}$. The finite-state
relation construction for arbitrary alphabets is proved here. Here the Fibonacci sequence starts
with zero and one. -/
public theorem IsRegular.fibLengthExtension {L : Language α} (hL : L.IsRegular) :
    IsRegular ({x | ∃ y : List α, x ++ y ∈ L ∧ y.length = Nat.fib x.length} : Language α) := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  refine regular_of_table M Nat.fib (fun n => (reach M (Nat.fib n), reach M (Nat.fib (n + 1))))
    (fun (r, s) => (s, Relation.Comp r s)) Prod.fst ?_ (fun _ => rfl)
  intro n
  simp only [Nat.fib_add_two, reach_add]

end Language

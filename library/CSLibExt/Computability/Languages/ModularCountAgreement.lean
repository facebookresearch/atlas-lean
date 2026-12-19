/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

/-! # Independent divisibility tests for the two counts of a binary word -/

@[expose] public section

namespace Cslib.Language

/-- **Opposite divisibility tests.** For natural moduli $m,n$, a binary word belongs to this
language when exactly one of the following holds: $m$ divides its number of zeros, or $n$
divides its number of ones. A count of zero is divisible by every positive modulus.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 1(p), p.
21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question asks for a DFA testing whether the zero count is even exactly when the one count is
not divisible by three. The language for arbitrary natural moduli is defined here. -/
def oppositeCountResidues (m n : ℕ) : Language Bool :=
  {w | m ∣ w.count false ↔ ¬ n ∣ w.count true}

/-- **A pair of modular counters.** For natural moduli $m,n$, start in the residue pair
$(0,0)$. A zero increments the first coordinate modulo $m$; a one increments the second
modulo $n$. Modulus zero uses an integer counter with no wraparound. The machine accepts
when exactly one coordinate is zero; for positive moduli the state space is finite.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 1(p), p.
21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise requests a DFA for moduli two and three. The pair of counters for arbitrary natural
moduli, including the unbounded zero-modulus case, is defined here. -/
def oppositeCountDFA (m n : ℕ) : DFA Bool (ZMod m × ZMod n) where
  step q b := if b then (q.1, q.2 + 1) else (q.1 + 1, q.2)
  start := (0, 0)
  accept := {q | q.1 = 0 ↔ q.2 ≠ 0}

private theorem scanResidues {m n : ℕ}
    (q : ZMod m × ZMod n) (w : List Bool) :
    (oppositeCountDFA m n).evalFrom q w = (q.1 + w.count false, q.2 + w.count true) := by
  induction w generalizing q with
  | nil => simp
  | cons b w ih =>
    rw [DFA.evalFrom_cons, ih]
    cases b <;> simp [oppositeCountDFA, add_left_comm, add_comm]

/-- **Recognition by the residue pair.** For natural moduli $m,n$, the two-counter
binary automaton accepts exactly those words for which divisibility of the zero count by $m$
and divisibility of the one count by $n$ have opposite truth values. A modulus of zero divides
only a zero count, and its integer counter never wraps around.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 1(p), p.
21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question asks for a DFA in the case of moduli two and three. Recognition by the chosen
counter construction, including the zero-modulus conventions, is proved here. -/
theorem oppositeCountDFA_accepts (m n : ℕ) :
    (oppositeCountDFA m n).accepts = oppositeCountResidues m n := by
  ext w
  change w ∈ (oppositeCountDFA m n).accepts ↔ (m ∣ w.count false ↔ ¬ n ∣ w.count true)
  rw [DFA.mem_accepts, DFA.eval, scanResidues]
  simp [oppositeCountDFA, ZMod.natCast_eq_zero_iff]

private def wordAt {m n : ℕ} (q : ZMod m × ZMod n) : List Bool :=
  List.replicate q.1.val false ++ List.replicate q.2.val true

private theorem scanAt {m n : ℕ} [NeZero m] [NeZero n] (q r : ZMod m × ZMod n) :
    (oppositeCountDFA m n).evalFrom q (wordAt r) = (q.1 + r.1, q.2 + r.2) := by
  simp [scanResidues, wordAt, List.count_replicate]

private theorem sameObservations {m n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (q r : ZMod m × ZMod n)
    (h : ∀ (x : ZMod m) (y : ZMod n),
      (q.1 + x = 0 ↔ q.2 + y ≠ 0) ↔ (r.1 + x = 0 ↔ r.2 + y ≠ 0)) : q = r := by
  classical
  let bad : Finset (ZMod n) := {-q.2, -r.2}
  have small : bad.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans_eq (by simp)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ bad := by
    by_contra! hx
    have all : (Finset.univ : Finset (ZMod n)) ⊆ bad := fun y _ => hx y
    have hle := Finset.card_le_card all
    simp only [Finset.card_univ, ZMod.card] at hle
    omega
  have hq : q.2 + y ≠ 0 := fun e => hy (by simp [bad, eq_neg_of_add_eq_zero_right e])
  have hr : r.2 + y ≠ 0 := fun e => hy (by simp [bad, eq_neg_of_add_eq_zero_right e])
  have he : r.1 = q.1 := sub_eq_zero.mp (by
    simpa [hq, hr, sub_eq_add_neg] using h (-q.1) y)
  have hf : r.2 = q.2 := sub_eq_zero.mp (by
    simpa [he, sub_eq_add_neg] using h (-q.1) (-q.2))
  exact Prod.ext he.symm hf.symm

/-- **Exact state cost of independent residue tests.** Let $m\ge1$ and $n\ge3$ be natural
numbers. A complete deterministic finite automaton over bits recognizes the words for which
exactly one of $m\mid\#0$ and $n\mid\#1$ holds, where the counts refer to the whole word.
The smallest possible number of states is $mn$. For $m=2$ and $n=3$ the minimum is six.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(p), p. 21,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for constructing
the automaton with moduli two and three. Minimality and the general count are proved here. -/
theorem oppositeCount_minimum (m n : ℕ) [NeZero m] [NeZero n] (hn : 3 ≤ n) :
    ((oppositeCountDFA m n).accepts = oppositeCountResidues m n ∧
      Fintype.card (ZMod m × ZMod n) = m * n) ∧
    ∀ {Q : Type} [Fintype Q] (D : DFA Bool Q), D.accepts = oppositeCountResidues m n →
      m * n ≤ Fintype.card Q := by
  refine ⟨⟨oppositeCountDFA_accepts .., by simp⟩, ?_⟩
  intro Q _ D hD
  let M := oppositeCountDFA m n
  have same : D.accepts = M.accepts := hD.trans (oppositeCountDFA_accepts m n).symm
  have reach (q : ZMod m × ZMod n) : M.eval (wordAt q) = q := by
    rw [DFA.eval, scanAt]; simp [M, oppositeCountDFA]
  have inj : Function.Injective (fun q : ZMod m × ZMod n => D.eval (wordAt q)) := by
    intro q r eq
    apply sameObservations hn q r
    intro x y
    let z := wordAt (x, y)
    have extD : wordAt q ++ z ∈ D.accepts ↔ wordAt r ++ z ∈ D.accepts := by
      simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
      exact Iff.of_eq (congrArg (fun u => D.evalFrom u z ∈ D.accept) eq)
    rw [same] at extD
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at extD
    change (M.evalFrom (M.eval (wordAt q)) z ∈ M.accept) ↔ _ at extD
    rw [reach q, show M.evalFrom M.start (wordAt r) = r from reach r] at extD
    dsimp only [M, z] at extD
    rw [scanAt, scanAt] at extD
    exact extD
  simpa using Fintype.card_le_of_injective _ inj

/-- **When both tests use parity.** On a binary word, the zero count and the one count have
opposite parity exactly when the length is odd. Thus the predicate obtained by setting both
moduli to two depends only on length, not on the order or identity of the bits.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 1(p), p.
21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a DFA with moduli two and three. The opposite-parity specialization with
both moduli two is proved here. -/
theorem mem_oppositeCount_two_two (w : List Bool) :
    w ∈ oppositeCountResidues 2 2 ↔ w.length % 2 = 1 := by
  have h : w.count false + w.count true = w.length := by
    induction w with
    | nil => rfl
    | cons a w ih => cases a <;> simp_all <;> omega
  change (2 ∣ w.count false ↔ ¬ 2 ∣ w.count true) ↔ w.length % 2 = 1
  omega

end Cslib.Language

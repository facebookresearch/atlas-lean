/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Strict threshold emptiness for probabilistic finite automata

A probabilistic finite automaton has a finite alphabet, a finite set of states, a start state, a
single accepting state, and for each letter $a$ a transition matrix $P_a$ with nonnegative rational
entries, rows summing to $1$ and $P_a(f, f) = 1$ at the accepting state $f$. A word
$w = a_1 \cdots a_n$ is accepted with probability $p_M(w) = (P_{a_1} \cdots P_{a_n})_{s, f}$, the
empty product being the identity. The strict threshold emptiness problem asks, for a rational
threshold $\lambda$, whether the strict cut-point language $\{w : p_M(w) > \lambda\}$ is empty.

**Setting.** The definitions and statements hold for any type of letters; the decision problem has a
finite one. The states form a finite type with decidable equality. Words are lists of letters, the
empty word included.

* `PFA`, `PFA.acceptProb`, `PFA.strictCutpointLanguage`, `PFA.StrictThresholdEmpty`: the
  automaton, the acceptance probability, the strict cut-point language and the emptiness problem.
* `PFA.strictThresholdEmpty_iff`, `PFA.not_strictThresholdEmpty_iff`: emptiness, and its
  string-existence form.
* `PFA.acceptProb_nil`, `PFA.acceptProb_nonneg`, `PFA.acceptProb_le_one`: the empty word and the
  range $[0, 1]$ of acceptance probabilities.

## References

* O. Madani, S. Hanks and A. Condon, *On the undecidability of probabilistic planning and
  infinite-horizon partially observable Markov decision problems*, AAAI 1999, Section 2 and
  Definition 1, in substance.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix

/-- **A probabilistic finite automaton.** For a set of letters and a finite set of states, a
transition matrix $P_a$ for each letter $a$, with nonnegative rational entries and rows summing to
$1$, a start state $s$ and a single accepting state $f$ with $P_a(f, f) = 1$ for every letter.

Source: O. Madani, S. Hanks and A. Condon, *On the undecidability of probabilistic planning and
infinite-horizon partially observable Markov decision problems*, AAAI 1999, Section 2, in
substance. Introduced here, as notation: this definition. -/
structure PFA (α Q : Type*) [Fintype Q] where
  /-- The transition matrix of each letter. -/
  trans : α → Matrix Q Q ℚ
  /-- The start state. -/
  start : Q
  /-- The accepting state. -/
  accept : Q
  /-- The transition probabilities are nonnegative. -/
  nonneg : ∀ a p q, 0 ≤ trans a p q
  /-- Every row of every transition matrix sums to one. -/
  row_sum : ∀ a p, ∑ q, trans a p q = 1
  /-- The accepting state is absorbing. -/
  accept_absorbing : ∀ a, trans a accept accept = 1

namespace PFA

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : PFA α Q)

/-- **The acceptance probability of a word.** For $w = a_1 \cdots a_n$, the entry
$(P_{a_1} \cdots P_{a_n})_{s, f}$ of the product of the transition matrices, the empty product being
the identity matrix.

Source: O. Madani, S. Hanks and A. Condon, *On the undecidability of probabilistic planning and
infinite-horizon partially observable Markov decision problems*, AAAI 1999, Section 2, in
substance. Introduced here, as notation: this definition. -/
def acceptProb (w : List α) : ℚ :=
  (w.map M.trans).prod M.start M.accept

/-- **The strict cut-point language** of a threshold $\lambda$: the words accepted with probability
greater than $\lambda$.

Source: O. Madani, S. Hanks and A. Condon, *On the undecidability of probabilistic planning and
infinite-horizon partially observable Markov decision problems*, AAAI 1999, Definition 1, in
substance. Introduced here, as notation: this definition. -/
def strictCutpointLanguage (lam : ℚ) : Set (List α) :=
  {w | lam < M.acceptProb w}

/-- **Strict threshold emptiness.** For a probabilistic finite automaton and a rational threshold
$\lambda$, the strict cut-point language of $\lambda$ is empty; the decision problem asks whether
this holds.

Source: O. Madani, S. Hanks and A. Condon, *On the undecidability of probabilistic planning and
infinite-horizon partially observable Markov decision problems*, AAAI 1999, Definition 1, in
substance. Introduced here, as notation: this definition. -/
def StrictThresholdEmpty (lam : ℚ) : Prop :=
  M.strictCutpointLanguage lam = ∅

/-- **The strict cut-point language of $\lambda$ is empty exactly when every word is accepted with
probability at most $\lambda$.**

Source: derived here, from the description of an empty set by its elements. -/
theorem strictThresholdEmpty_iff (lam : ℚ) :
    M.StrictThresholdEmpty lam ↔ ∀ w, M.acceptProb w ≤ lam := by
  simp [StrictThresholdEmpty, strictCutpointLanguage, Set.eq_empty_iff_forall_notMem]

/-- **String-existence form: the strict cut-point language of $\lambda$ is nonempty exactly when
some word is accepted with probability greater than $\lambda$.**

Source: derived here, from the description of an empty set by its elements. -/
theorem not_strictThresholdEmpty_iff (lam : ℚ) :
    ¬ M.StrictThresholdEmpty lam ↔ ∃ w, lam < M.acceptProb w := by
  simp [strictThresholdEmpty_iff]

/-- **The empty word is accepted with probability $1$ if the start state is accepting, and $0$
otherwise.**

Source: derived here, from the entries of the identity matrix. -/
@[simp] theorem acceptProb_nil : M.acceptProb [] = if M.start = M.accept then 1 else 0 := by
  simp [acceptProb, Matrix.one_apply]

-- Products of transition matrices are row stochastic.
private theorem prod_mem_rowStochastic (w : List α) :
    (w.map M.trans).prod ∈ rowStochastic ℚ Q :=
  list_prod_mem fun P hP => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hP
    exact mem_rowStochastic_iff_sum.2 ⟨M.nonneg a, M.row_sum a⟩

/-- **Every word is accepted with nonnegative probability.**

Source: derived here, from the nonnegativity of the entries of a row-stochastic matrix. -/
theorem acceptProb_nonneg (w : List α) : 0 ≤ M.acceptProb w :=
  nonneg_of_mem_rowStochastic (M.prod_mem_rowStochastic w)

/-- **Every word is accepted with probability at most $1$.**

Source: derived here, from the bound 1 on the entries of a row-stochastic matrix. -/
theorem acceptProb_le_one (w : List α) : M.acceptProb w ≤ 1 :=
  le_one_of_mem_rowStochastic (M.prod_mem_rowStochastic w)

end PFA

end Cslib.Algorithms.Lean.MarkovDecision

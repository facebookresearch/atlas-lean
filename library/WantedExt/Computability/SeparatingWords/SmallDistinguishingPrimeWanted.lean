/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

/-!
# A small prime distinguishing two counts

Two distinct numbers up to $n$ differ modulo some prime of size $O(\log n)$; this is how two
words of different lengths are separated by an automaton with few states.

## References

* [E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating
  words*][demaine2011separating]
-/

public section

namespace Cslib.SeparatingWordsWanted

/-- **A small prime distinguishing two counts.** There are constants $C > 0$ and $n_0 \ge 2$ such
that for every integer $n \ge n_0$ and any two distinct integers $i, j \in \{0, \dots, n\}$, some
prime $p \le C \log n$ satisfies $i \not\equiv j \pmod p$. Here $\log$ is the natural
logarithm.

Source: [E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating words*
(§1, Lemma 1, p. 2)][demaine2011separating], which gives the bound $4.4 \log n$ and attributes
the lemma to an earlier work; the statement here is its asymptotic form. -/
theorem_wanted small_distinguishing_prime :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ i j : ℕ, i ≤ n → j ≤ n → i ≠ j →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ C * Real.log n ∧ ¬ i ≡ j [MOD p]

end Cslib.SeparatingWordsWanted

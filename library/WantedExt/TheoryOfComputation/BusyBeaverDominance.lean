/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.BusyBeaver
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Cslib.BusyBeaver

/-- **Eventual dominance of the Busy Beaver score and shift functions.** Among the halting
$n$-state binary Turing machines started on a blank tape, let $\Sigma(n)$ be the greatest
number of ones left at halt and $S(n)$ the greatest number of steps taken. For every total
computable function $f$ on the natural numbers there is a threshold $N$ such that both
$\Sigma(n)>f(n)$ and $S(n)>f(n)$ for every $n\ge N$. Neither function is computable.

Source: P. Michel, *The Busy Beaver Competition: a historical survey*, version 7 (2022),
[arXiv:0906.3749v7](https://arxiv.org/abs/0906.3749v7), §§1.1–1.2, p. 2 (both functions); S.
Aaronson, [*The Busy Beaver Frontier*](https://www.scottaaronson.com/papers/bb.pdf), ACM SIGACT
News 51(3) (2020), §1, Proposition 2 (the shift function). -/
public theorem_wanted busyBeaver_dominates_computable :
    (∀ f : ℕ → ℕ, Computable f → ∃ N : ℕ, ∀ n ≥ N, f n < busyBeaverOnes n ∧
      f n < busyBeaverSteps n) ∧ ¬ Computable busyBeaverOnes ∧ ¬ Computable busyBeaverSteps

end Cslib.BusyBeaver

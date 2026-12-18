/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.SAT.SchoeningTrial

/-!
# Success probability of one Schöning trial

`Cslib.Logic.LegacyPL.CNF.Schoening.trial_success_probability_lower_bound` states that, for
`3 ≤ k` and a satisfiable `CNF` whose variable indices are below `n` and whose clauses are lists
of length at most `k`, the probability that `Cslib.Logic.LegacyPL.CNF.Schoening.trial` returns
an assignment (the event `{o | o.isSome}` under `PMF.toOuterMeasure`) is at least
`1 / (3n + 1) * (k / (2 (k - 1)))^n * ((k - 1) / k)^(k - 3)`.

`CSLibExt.Algorithms.SAT.SchoeningTrialBounds` proves the case `n = 0`
(`trial_success_eq_one_of_zero`) and compares this bound with `2 / 3 * (k / (2 (k - 1)))^m` for
`m ≤ n` and `1 ≤ n` (`success_bound_le_two_thirds_mul_pow`).
-/

namespace Cslib.Logic.LegacyPL.CNF.Schoening

/-- **Success probability of one Schöning trial.** Let $k \ge 3$ and $n$ be natural numbers.
Let $\varphi$ be a CNF formula, that is, a finite list of clauses, each a finite list of
literals $(x, b)$ with a variable index $x \in \mathbb{N}$ and a polarity
$b \in \{\mathrm{true}, \mathrm{false}\}$. Assume that every variable index occurring in
$\varphi$ is less than $n$, that every clause of $\varphi$ has at most $k$ entries, a literal
repeated in a clause being counted once per occurrence, and that $\varphi$ is satisfiable: some
assignment $v : \mathbb{N} \to \{\mathrm{true}, \mathrm{false}\}$ gives every clause of
$\varphi$ a literal $(x, b)$ with $v(x) = b$.

A Schöning trial on $\varphi$ draws an assignment $a$ of the variables $0, \dots, n - 1$
uniformly at random among the $2^n$ such assignments and allows at most $3n$ flips. At each
step it first checks $a$, also when no flip is left, and returns $a$ if $a$ satisfies
$\varphi$. Otherwise let $C$ be the first clause of $\varphi$, in list order, that $a$
falsifies. If no flip is left or $C$ is empty, the trial returns no assignment; otherwise it
picks one of the positions of the list $C$ uniformly at random, changes the value under $a$ of
the variable of the literal in that position, and goes on with one flip fewer.

Then the trial returns an assignment with probability at least
$$p_{k,n} = \frac{1}{3n+1}\left(\frac{k}{2(k-1)}\right)^{n}\left(\frac{k-1}{k}\right)^{k-3}.$$

Source claims: For a satisfiable formula with $m$ variables whose clauses are sets of at most
$k \ge 3$ literals, Welzl's notes bound from below by
$\frac{2}{3}\left(\frac{k}{2(k-1)}\right)^{m}$ the probability that one run of their procedure
with at most $3m$ flips finds a satisfying assignment, comparing the run with a biased random
walk through a coupling argument that they leave out. That run starts from a uniformly random
assignment of the variables that occur in the formula, may work on any falsified clause, and
flips a uniformly random literal of it (E. Welzl, *Boolean Satisfiability—Combinatorics and
Algorithms*, lecture notes, version Spring 2016, §1.3, p. 12, §7.2, p. 147, and §7.2.1,
pp. 148–153, with Lemma 7.9 and the estimate after it on pp. 152–153).

Sources:
- [E. Welzl, *Boolean Satisfiability—Combinatorics and Algorithms*, lecture notes, version
  Spring 2016 (§1.3, p. 12; §7.2, p. 147; §7.2.1, pp. 148–153)][welzl2016boolean]. This
  statement takes the variables $0, \dots, n - 1$ for any $n$ above every variable index,
  allows $3n$ flips, works on the first falsified clause and picks a uniformly random position
  in its list. That $p_{k,n} \le \frac{2}{3}\left(\frac{k}{2(k-1)}\right)^{m}$ when $n \ge 1$,
  where $m \le n$ is the number of variables that occur in $\varphi$, and that the trial returns
  an assignment with probability one when $n = 0$, are derived here.
- [U. Schöning, *A Probabilistic Algorithm for k-SAT and Constraint Satisfaction Problems*,
  40th IEEE Symposium on Foundations of Computer Science (FOCS),
  1999][schoening1999probabilistic] (not read; unverified). -/
public theorem_wanted trial_success_probability_lower_bound (k : ℕ) (hk : 3 ≤ k) (n : ℕ)
    (φ : CNF) (hsat : CNFSat φ) (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hwidth : ∀ c ∈ φ, c.length ≤ k) :
    ENNReal.ofReal (1 / (3 * n + 1 : ℝ) * ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ n *
      (((k : ℝ) - 1) / k) ^ (k - 3)) ≤ (trial φ hφ).toOuterMeasure {o | o.isSome}

end Cslib.Logic.LegacyPL.CNF.Schoening

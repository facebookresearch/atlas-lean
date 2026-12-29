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
`3 ≤ k` and a satisfiable `CNF` whose variable indices are exactly `0, …, n - 1` (`hφ` and
`hvars`) and whose clauses have pairwise distinct variables (`hdistinct`) and length at most `k`
(`hwidth`), the probability that `Cslib.Logic.LegacyPL.CNF.Schoening.trial` returns an
assignment (the event `{o | o.isSome}` under `PMF.toOuterMeasure`) is greater than
`2 / 3 * (k / (2 (k - 1)))^n`. The hypotheses put the trial in the setting of Welzl's notes.

The case `n = 0` is `Cslib.Logic.LegacyPL.CNF.Schoening.trial_success_eq_one_of_zero` in
`CSLibExt.Algorithms.SAT.SchoeningTrial`.
-/

namespace Cslib.Logic.LegacyPL.CNF.Schoening

/-- **Success probability of one Schöning trial.** Let $k \ge 3$ and $n$ be natural numbers.
Let $\varphi$ be a CNF formula, that is, a finite list of clauses, each a finite list of
literals $(x, b)$ with a variable index $x \in \mathbb{N}$ and a polarity
$b \in \{\mathrm{true}, \mathrm{false}\}$. Assume that the variable indices occurring in
$\varphi$ are exactly $0, \dots, n - 1$; that no variable index occurs twice in a clause of
$\varphi$ (no clause repeats a literal or holds a literal together with its negation); that
every clause of $\varphi$ has at most $k$ literals; and that $\varphi$ is satisfiable: some
assignment $v : \mathbb{N} \to \{\mathrm{true}, \mathrm{false}\}$ gives every clause of
$\varphi$ a literal $(x, b)$ with $v(x) = b$.

A Schöning trial on $\varphi$ draws an assignment $a$ of the variables $0, \dots, n - 1$
uniformly at random among the $2^n$ such assignments and allows at most $3n$ flips. At each
step it first checks $a$, also when no flip is left, and returns $a$ if $a$ satisfies
$\varphi$. Otherwise let $C$ be the first clause of $\varphi$, in list order, that $a$
falsifies. If no flip is left or $C$ is empty, the trial returns no assignment; otherwise it
picks one of the positions of the list $C$ uniformly at random, changes the value under $a$ of
the variable of the literal in that position, and goes on with one flip fewer.

Then the trial returns an assignment with probability greater than
$$\frac{2}{3}\left(\frac{k}{2(k-1)}\right)^{n}.$$

Sources:
- [E. Welzl, *Boolean Satisfiability—Combinatorics and Algorithms*, lecture notes, version
  Spring 2016 (§0.2, p. x; §1.3, p. 12; §3.2, p. 81; §7.2, p. 147; §7.2.1, pp. 148–153, with
  Lemma 7.9 and the estimate after it on pp. 152–153)][welzl2016boolean]. For a satisfiable
  formula with $n \ge 1$ variables whose clauses are sets of at most $k \ge 3$ pairwise strictly
  distinct literals, the notes consider one run of their procedure: a uniformly random
  assignment of the $n$ variables, then at most $3n$ flips, each of a uniformly random literal
  of an unsatisfied clause that may be chosen in any way, checking the assignment before the
  first flip and after each flip. They show that a biased random walk started at the Hamming
  distance from that assignment to a fixed satisfying one reaches $0$ within $3n$ steps with
  probability greater than $\frac{2}{3}\left(\frac{k}{2(k-1)}\right)^{n}$, and they take this
  as a lower bound for the probability that the run finds a satisfying assignment. The source
  does not prove this last step: it leaves out the coupling of the run with the walk. This
  statement takes the first falsified clause in list order, one of the choices that the notes
  allow, and a uniformly random position in its list, which under the hypotheses above is a
  uniformly random literal. The source does not prove the case $n = 0$, as its estimate takes
  $n$ positive; that case is derived here.
- [U. Schöning, *A Probabilistic Algorithm for k-SAT and Constraint Satisfaction Problems*,
  40th IEEE Symposium on Foundations of Computer Science (FOCS),
  1999][schoening1999probabilistic] (not read; unverified). -/
public theorem_wanted trial_success_probability_lower_bound (k : ℕ) (hk : 3 ≤ k) (n : ℕ)
    (φ : CNF) (hsat : CNFSat φ) (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hvars : ∀ x < n, ∃ c ∈ φ, ∃ b, (x, b) ∈ c)
    (hdistinct : ∀ c ∈ φ, (c.map Prod.fst).Nodup)
    (hwidth : ∀ c ∈ φ, c.length ≤ k) :
    ENNReal.ofReal (2 / 3 * ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ n) <
      (trial φ hφ).toOuterMeasure {o | o.isSome}

end Cslib.Logic.LegacyPL.CNF.Schoening

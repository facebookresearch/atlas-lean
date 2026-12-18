/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.UniformOn
public import MathlibExt.Probability.Combinatorics.BallsIntoBins

/-!
# Balls into bins with $d$ choices

In the $(m, n, d)$-problem, $m$ balls are placed one at a time into $n$ bins that start empty,
and each ball comes with $d$ bins drawn for it, repetitions allowed. The greedy algorithm puts
each ball into one of its drawn bins of least load at that moment. This file defines:

* `TieBreakingRule n d`: a rule that returns, from the placement of the balls placed so far and
  the $d$ bins drawn for the next ball, the index of a drawn bin of least load. It settles ties
  between several such bins in any way, so the greedy algorithm is a family of processes, one for
  each rule. There is no rule for $d = 0$.
* `greedyPlacement ρ c`: the placement that the greedy algorithm with the rule `ρ` makes on the
  choice sequence `c : Fin m → Fin d → Fin n`, whose entry `c i k` is the `k`-th bin drawn for
  ball `i`.
* `greedyPlacementLaw m ρ`: the law of that placement when the choice sequence is uniform over all
  choice sequences, that is, when the $md$ draws are independent and uniform over the bins.

The load of a bin and the maximum load of a placement are `load` and `maxLoad` of
`MathlibExt.Probability.Combinatorics.BallsIntoBins`; the maximum load is $0$ when there are no
bins.

## References

* [Y. Azar, A. Z. Broder, A. R. Karlin and E. Upfal, *Balanced allocations* (Section 2 and
  Section 1) (not read; unverified)][azar1999balanced]
* [M. Mitzenmacher, A. W. Richa and R. Sitaraman, *The Power of Two Random Choices: A Survey of
  Techniques and Results* (Section 1, p. 1; Section 1.2, p. 5; Section 2.1, Theorem 1, p. 8,
  and p. 12; Section 3.1.1, pp. 23–24)][mitzenmacher2001power]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BallsIntoBins

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Combinatorics.BallsIntoBins

/-- **Tie-breaking rule for greedy allocation.** Let $n$ and $d$ be natural numbers: the number of
bins and the number of bins drawn for each ball. For a natural number $i$, a placement of $i$
balls is a map $f$ from the balls $\{0, \dots, i - 1\}$ to the bins $\{0, \dots, n - 1\}$, and the
load $\ell_f(j)$ of a bin $j$ under $f$ is the number of balls $b$ with $f(b) = j$. A tie-breaking
rule $\rho$ assigns to every natural number $i$, every placement $f$ of $i$ balls and every
$d$-tuple $v = (v_0, \dots, v_{d - 1})$ of bins, repetitions allowed, an index
$\rho(f, v) \in \{0, \dots, d - 1\}$ such that $\ell_f(v_{\rho(f, v)}) \le \ell_f(v_k)$ for every
$k \in \{0, \dots, d - 1\}$. When several of the bins $v_0, \dots, v_{d - 1}$ have the least load,
$\rho(f, v)$ may be the index of any of them, chosen as a function of $f$ and $v$. There is no
tie-breaking rule when $d = 0$.

Sources:
- [Y. Azar, A. Z. Broder, A. R. Karlin and E. Upfal, *Balanced allocations* (Section 2)
  (not read; unverified)][azar1999balanced]
- [M. Mitzenmacher, A. W. Richa and R. Sitaraman, *The Power of Two Random Choices: A Survey of
  Techniques and Results* (Section 3.1.1, pp. 23–24)][mitzenmacher2001power], for tie-breaking
  rules of the greedy algorithm. -/
structure TieBreakingRule (n d : ℕ) where
  /-- The index $\rho(f, v)$, for the placement $f$ of the balls placed so far and the $d$-tuple
  $v$ of bins drawn for the next ball. -/
  pick : ∀ {i : ℕ}, (Fin i → Fin n) → (Fin d → Fin n) → Fin d
  /-- Under $f$, the bin $v_{\rho(f, v)}$ has load at most that of every bin $v_k$. -/
  load_pick_le : ∀ {i : ℕ} (f : Fin i → Fin n) (v : Fin d → Fin n) (k : Fin d),
    load f (v (pick f v)) ≤ load f (v k)

variable {n d : ℕ}

/-- **Greedy placement with $d$ choices.** Let $m$, $n$ and $d$ be natural numbers. Let $c$ be a
choice sequence, which assigns to each ball $i \in \{0, \dots, m - 1\}$ and each index
$k \in \{0, \dots, d - 1\}$ a bin $c(i, k) \in \{0, \dots, n - 1\}$, the $k$-th bin drawn for ball
$i$; the bins drawn for one ball may repeat. Write $c_i = (c(i, 0), \dots, c(i, d - 1))$. Let
$\rho$ be a tie-breaking rule for $n$ bins and $d$ choices: for every placement $f$ of some balls
into the bins and every $d$-tuple $v$ of bins, it returns an index $\rho(f, v)$ with
$\ell_f(v_{\rho(f, v)}) \le \ell_f(v_k)$ for every $k \in \{0, \dots, d - 1\}$, where
$\ell_f(j)$ is the number of balls that $f$ puts into the bin $j$. The greedy placement places
the balls one at a time, in the order $0, 1, \dots, m - 1$, into bins that start empty: $g_0$ is
the placement of no balls, $g_{i + 1}$ extends $g_i$ by putting ball $i$ into its drawn bin
$c(i, \rho(g_i, c_i))$, and the greedy placement is $g_m$.

Sources:
- [Y. Azar, A. Z. Broder, A. R. Karlin and E. Upfal, *Balanced allocations* (Section 2 and
  Section 1) (not read; unverified)][azar1999balanced]
- [M. Mitzenmacher, A. W. Richa and R. Sitaraman, *The Power of Two Random Choices: A Survey of
  Techniques and Results* (Section 1, p. 1; Section 1.2, p. 5; Section 2.1, Theorem 1, p. 8,
  and p. 12)][mitzenmacher2001power], for the process, restated from the first work. -/
def greedyPlacement (ρ : TieBreakingRule n d) :
    ∀ {m : ℕ}, (Fin m → Fin d → Fin n) → Fin m → Fin n
  | 0, _ => Fin.elim0
  | m + 1, c =>
    let g := greedyPlacement ρ fun i : Fin m => c i.castSucc
    Fin.snoc g (c (Fin.last m) (ρ.pick g (c (Fin.last m))))

/-- **Balls into bins with $d$ choices.** Let $m$, $n$ and $d$ be natural numbers: the numbers of
balls, of bins and of bins drawn for each ball. A choice sequence $c$ assigns to each ball
$i \in \{0, \dots, m - 1\}$ and each index $k \in \{0, \dots, d - 1\}$ a bin
$c(i, k) \in \{0, \dots, n - 1\}$, the bins drawn for one ball possibly repeating; write
$c_i = (c(i, 0), \dots, c(i, d - 1))$. Let $\rho$ be a tie-breaking rule for $n$ bins and $d$
choices: for every placement $f$ of some balls into the bins and every $d$-tuple $v$ of bins, it
returns an index $\rho(f, v)$ with $\ell_f(v_{\rho(f, v)}) \le \ell_f(v_k)$ for every
$k \in \{0, \dots, d - 1\}$, where $\ell_f(j)$ is the number of balls that $f$ puts into the bin
$j$. The greedy placement $g_c$ places the balls one at a time, in the order
$0, 1, \dots, m - 1$, into bins that start empty, each ball $i$ into its drawn bin
$c(i, \rho(f_i, c_i))$, where $f_i$ is the placement of the balls $0, \dots, i - 1$ made before
it. In the random $(m, n, d)$-problem the $md$ bins $c(i, k)$ are drawn independently and
uniformly: $c$ is drawn from the uniform measure on the finite set of all choice sequences. This
is the law of $g_c$: the measure on the placements of the balls $\{0, \dots, m - 1\}$ into the
bins $\{0, \dots, n - 1\}$ that gives each set $A$ of placements the uniform measure of the set
of choice sequences $c$ with $g_c \in A$. There is no tie-breaking rule when $d = 0$; when
$n = 0$, $m \ge 1$ and $d \ge 1$, there is no choice sequence and the law is the zero measure.

Sources:
- [Y. Azar, A. Z. Broder, A. R. Karlin and E. Upfal, *Balanced allocations* (Section 2 and
  Section 1) (not read; unverified)][azar1999balanced]
- [M. Mitzenmacher, A. W. Richa and R. Sitaraman, *The Power of Two Random Choices: A Survey of
  Techniques and Results* (Section 1, p. 1; Section 1.2, p. 5; Section 2.1, Theorem 1, p. 8,
  and p. 12)][mitzenmacher2001power], for the random process, restated from the first work. -/
noncomputable def greedyPlacementLaw (m : ℕ) (ρ : TieBreakingRule n d) :
    Measure (Fin m → Fin n) :=
  (uniformOn (Set.univ : Set (Fin m → Fin d → Fin n))).map (greedyPlacement ρ)

end Cslib.Algorithms.Lean.BallsIntoBins

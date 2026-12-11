# The busy beaver function dominates every computable function

Use Radó's Turing machines: a machine with $n$ states has one two-way infinite tape over the symbols $\{0, 1\}$, and for each state and
scanned symbol a transition that writes a symbol, moves the head one square left or right, and either enters a state or halts. Let
$S(n)$, the [shift function](busy-beaver-steps.md), be the largest number of steps taken by an $n$-state machine that halts when started
in its initial state on the all-$0$ tape, and $\Sigma(n) \le S(n)$, the [score function](busy-beaver-ones.md), the largest number of $1$s such a
machine leaves on its tape when it halts.

**Theorem.** For every computable $f : \mathbb{N} \to \mathbb{N}$ there is $n_f$ such that $\Sigma(n) > f(n)$ and $S(n) > f(n)$ for all
$n \ge n_f$. In particular neither $\Sigma$ nor $S$ is computable.

Proof (Radó): let $F(x) = \sum_{i=0}^{x} (f(i) + i^2)$. Then $F$ is computable, $F(x) \ge f(x)$, $F(x) \ge x^2$ and $F(x + 1) > F(x)$. Let
$M_F$, with $C$ states, [compute $F$ in unary](busy-beaver-machines-compute-computable-functions.md). For $x \ge 1$,
[run](running-one-machine-after-another.md) the $(x + 1)$-state machine that [prints $x + 1$ ones](a-block-of-ones-on-the-blank-tape.md)
and then $M_F$ twice. This machine has $1 + x + 2C$ states and, started on the blank tape, halts with three blocks of $x + 1$, $F(x) + 1$
and $F(F(x)) + 1$ ones, separated by single $0$s; so $\Sigma(1 + x + 2C) \ge 3 + x + F(x) + F(F(x))$. For all large $x$,
$F(x) \ge x^2 > 1 + x + 2C$, and since $F$ is increasing, $F(F(x)) > F(1 + x + 2C) \ge f(1 + x + 2C)$. Setting $n = 1 + x + 2C$ gives
$\Sigma(n) > f(n)$ for all large $n$. Finally [$S(n) \ge \Sigma(n)$](busy-beaver-ones-le-steps.md) for every $n$, so $S(n) > f(n)$ for all
large $n$ too.

## Depends on

- [Busy Beaver shift function](busy-beaver-steps.md)
- [Busy Beaver score function](busy-beaver-ones.md)

## Proof depends on

- [Busy Beaver machines compute every computable function in unary](busy-beaver-machines-compute-computable-functions.md)
- [A block of ones on the blank tape](a-block-of-ones-on-the-blank-tape.md)
- [Running one Busy Beaver machine after another](running-one-machine-after-another.md)
- [The Busy Beaver score is at most the shift](busy-beaver-ones-le-steps.md)

## Sources

- T. Radó, "On non-computable functions", *Bell System Technical Journal* 41(3):877–884, 1962: Section V, Theorem, p. 881, with its
  proof (the statement and proof for $\Sigma$), and Section VI, (11) and (12), for $S$.
- S. Aaronson, "The Busy Beaver frontier", *ACM SIGACT News* 51(3):32–54, 2020, <https://www.scottaaronson.com/papers/bb.pdf>: Section 1
  (the machine model, Figure 1, the definition of $BB(n)$, which is Radó's $S(n)$, and of $\Sigma(n) \le S(n)$) and Proposition 2 with its
  proof (the statement for $S$, by a different construction).

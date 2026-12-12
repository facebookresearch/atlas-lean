# Superpolynomial cutting planes lower bounds for random 3-CNFs

For a random 3-CNF with $n$ variables and $\lceil \Delta n \rceil$ clauses, with $\Delta$ a large constant, does every cutting planes refutation have size $n^{\omega(1)}$, or even $2^{n^{\Omega(1)}}$, with high probability? Such a bound holds for random $k$-CNFs when $k = \Theta(\log n)$ but is open for constant $k$.

For $n \ge 3$ and $\Delta > 0$ let $F \sim \mathcal{F}(n, \Delta, 3)$ be a CNF with $m = \lceil \Delta n \rceil$ clauses chosen independently and uniformly from the $8\binom{n}{3}$ clauses on three distinct variables over $x_1, \dots, x_n$. A *cutting planes* refutation of $F$ is a sequence of linear inequalities $\sum_i a_i x_i \ge b$ with integer coefficients, each of which is an axiom $x_i \ge 0$ or $-x_i \ge -1$, the inequality $\sum_{\ell \in C} \ell \ge 1$ of a clause $C$ of $F$ (with $\neg x_i$ read as $1 - x_i$), or follows from earlier lines by addition, multiplication by a positive integer, or division: from $\sum_i a_i x_i \ge b$ with a positive integer $c$ dividing every $a_i$, derive $\sum_i (a_i/c) x_i \ge \lceil b/c \rceil$. It ends with $0 \ge 1$. Its size is the number of lines.

For every constant $\Delta > \ln 2 / \ln(8/7)$, $F$ is unsatisfiable with probability $1 - o(1)$ by the first-moment bound.

**Open question.** Is there a constant $\Delta_0$ such that for every constant $\Delta \ge \Delta_0$, with probability $1 - o(1)$ as $n \to \infty$, every cutting planes refutation of $F \sim \mathcal{F}(n, \Delta, 3)$ has $n^{\omega(1)}$ lines? The conjectured strength is $2^{n^{\Omega(1)}}$ lines.

## Depends on

None.

## Proof depends on

None.

## What would settle it

A high-probability lower bound of $n^{\omega(1)}$ lines at arbitrarily large fixed clause densities settles it positively. A bound at one density is not enough: it covers the smaller densities, but adding clauses can shorten a refutation. The same bound for random $k$-CNFs with any fixed $k \ge 3$ would already go beyond the [logarithmic-width result](../../stabbing-planes-and-semi-algebraic-branching/random-cnf-cutting-planes.md). Polynomial-size cutting planes refutations of random 3-CNFs with constant positive probability at some constant density refute it. Known methods derive cutting planes lower bounds from monotone real circuit lower bounds for unsatisfiability certificates, which are not available for constant clause width.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Chvátal and Szemerédi proved exponential resolution lower bounds for random 3-CNFs of constant density. Hrubeš and Pudlák, and independently Fleming, Pankratov, Pitassi and Robere, proved exponential cutting planes lower bounds for random $k$-CNFs with $k = \Theta(\log n)$, and their methods do not cover constant $k$.

## Sources

- N. Fleming, D. Pankratov, T. Pitassi and R. Robere, "Random $\Theta(\log n)$-CNFs are hard for cutting planes", FOCS (2017); *Journal of the ACM* 69 (2022); [ECCC TR17-045](https://eccc.weizmann.ac.il/report/2017/045).
- P. Hrubeš and P. Pudlák, "Random formulas, monotone circuits, and interpolation", FOCS (2017).
- V. Chvátal and E. Szemerédi, "Many hard examples for resolution", *Journal of the ACM* 35 (1988).

# A natural-quantifier test for divergence of analytic output

For a coded [analytic machine and input](analytic-machine-convergence.md),
let $\vec y_n$ denote its $n$th printed vector, indexed from $1$, when that
vector exists. The input is outside the convergence set $\mathbb K$ exactly
when at least one of the following holds:

1. There is a positive index $j$ such that for every step bound $\ell$ the
   machine has not printed $j$ vectors within $\ell$ steps.
2. For every positive index cutoff $N$ there are $n,m\ge N$ and a step bound
   $\ell$ within which both vectors are printed and
   $\dim\vec y_n\ne\dim\vec y_m$.
3. There is an integer $k\ge1$ such that for every positive index cutoff $N$
   there are $n,m\ge N$ and a step bound $\ell$ within which both vectors are
   printed with the same dimension and
   $\lVert\vec y_n-\vec y_m\rVert_1\ge 1/k$.

The first case includes an infinite computation that stops printing. The
second excludes all outputs without an eventual dimension. If neither occurs,
there is an infinite tail in one $\mathbb R^d$; in that complete normed space
the last case is exactly failure of the Cauchy criterion. The comparisons in
the last two cases concern vectors actually printed, and the last does not
subtract vectors of different dimensions.

For each given step bound, finite simulation of the constant-free code and
exact comparison of its printed data are BSS-decidable. The three clauses can
therefore be written together as one
$\exists u\in\mathbb N\;\forall v\in\mathbb N\;\exists w\in\mathbb N$ formula
with a BSS-decidable matrix: encode the case and its outer witness in $u$,
use $v$ for the step bound or index cutoff, and encode the bounded-simulation
witnesses in $w$ when required. If malformed codes are included as vectors in
the ambient space, their syntactic rejection gives a separate decidable case
of the complement.

## Depends on

- [The convergence problem for analytic machines](analytic-machine-convergence.md)
- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Sources

- T. Gärtner and M. Ziegler, “Real analytic machines and degrees: a topological view on algebraic limiting computation”, *Logical Methods in Computer Science* 7(3):11 (2011), [arXiv:1006.0398v3](https://arxiv.org/abs/1006.0398v3): §1.6, Eq. (1.4), §3.3, Definition 3.10 and the proof of Theorem 3.11(c), pp. 17–18. The displayed bounded-simulation test there is for non-Cauchy scalar output; the finite-output and dimension clauses make explicit the other cases in their convergence convention.

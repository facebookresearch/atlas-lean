# Naïve semidecidability and reduction to convergence

A set $S\subseteq\mathbb R^*$ is *naïvely semidecidable* if there is a weakly
analytic machine that prints an infinite sequence converging to the real number
$0$ on inputs in $S$, and fails to produce a convergent infinite sequence on
inputs outside $S$. In particular, finite output outside $S$ is allowed.

A set $S\subseteq\mathbb R^*$ is naïvely semidecidable if and only if
$S\preceq\mathbb K$, where $\mathbb K$ is the convergence problem for
constant-free analytic program codes and $\preceq$ requires a total
BSS-computable reduction. The target problem asks merely for convergence;
its input machine is not required to have limit $0$.

In the forward direction, package the fixed semidecider code with its input
and any real parameters.

## Depends on

- [Analytic machines](analytic-machines.md)
- [The convergence problem for analytic machines](analytic-machine-convergence.md)
- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

- [A natural-quantifier normal form for the third real halting problem](third-real-halting-normal-form.md)
- [A natural-quantifier test for divergence of analytic output](analytic-output-divergence-normal-form.md)
- [A dyadic-output construction for a natural-quantifier predicate](dyadic-search-analytic-output.md)

## Remarks

The source’s claims beyond the statement above.

> Diagonalization shows [HVS95] that $\mathbb K$ is undecidable to a weakly analytic machine

Gärtner and Ziegler, §3.3, p. 17, immediately after Definition 3.10.

## Sources

- T. Gärtner and M. Ziegler, “Real analytic machines and degrees: a topological view on algebraic limiting computation”, *Logical Methods in Computer Science* 7(3):11 (2011), [arXiv:1006.0398v3](https://arxiv.org/abs/1006.0398v3): §3.3, Definition 3.10, Theorem 3.11(a,b) and the construction in the proof of (c,d), pp. 17–18. The earlier diagonalization is attributed there to G. Hotz, G. Vierke and B. Schieffer, “Analytic Machines”, ECCC 2 (1995).

# Blum–Shub–Smale Conjecture: P Differs from NP over the Real and Complex Numbers

It is conjectured that $\mathsf{P}_{\mathbb{R}} \ne \mathsf{NP}_{\mathbb{R}}$ and $\mathsf{P}_{\mathbb{C}} \ne \mathsf{NP}_{\mathbb{C}}$ in the Blum-Shub-Smale model of computation over the reals and over the complex numbers; Smale lists the question with the classical one among his problems for the twenty-first century.

Let $K$ be $\mathbb{R}$ or $\mathbb{C}$ and $K^\infty = \bigsqcup_{n \ge 0} K^n$. A [Blum-Shub-Smale machine](../../computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md) over $K$ computes with exact field operations and finitely many constants from $K$, branching on $x \ge 0$ for $K = \mathbb{R}$ and on $x = 0$ for $K = \mathbb{C}$; an input $x \in K^n$ has size $n$ and each operation costs one step. $\mathsf{P}_K$ is the class of $S \subseteq K^\infty$ decided by such a machine in time polynomial in $n$, and $S \in \mathsf{NP}_K$ when there are a polynomial $p$ and $V \in \mathsf{P}_K$ with $x \in S$ exactly when $(x, y) \in V$ for some $y \in K^{p(n)}$.

**Conjecture.** $\mathsf{P}_{\mathbb{R}} \ne \mathsf{NP}_{\mathbb{R}}$ and $\mathsf{P}_{\mathbb{C}} \ne \mathsf{NP}_{\mathbb{C}}$.

Blum, Shub and Smale proved that the Hilbert Nullstellensatz problem (does a finite system of complex polynomial equations have a common zero?) is $\mathsf{NP}_{\mathbb{C}}$-complete, and that deciding whether a real polynomial of degree at most $4$ has a real zero is $\mathsf{NP}_{\mathbb{R}}$-complete, so each half of the conjecture says the corresponding problem is not in $\mathsf{P}_K$.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](../../computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

None.

## What would settle it

For each $K$, a proof is a superpolynomial lower bound on the running time of BSS machines over $K$ for the complete problem above; a refutation is a polynomial-time BSS algorithm for it. Shub and Smale relate the complex case to the $\tau$-conjecture on integer zeros of univariate polynomials computed by short straight-line programs.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Both complete problems are decidable in time exponential in the input size, and no superpolynomial lower bound for either is known in the full model with arbitrary constants.

## Sources

- L. Blum, M. Shub, S. Smale, "On a theory of computation and complexity over the real numbers: NP-completeness, recursive functions and universal machines", *Bulletin of the American Mathematical Society* 21(1) (1989) 1-46, [doi:10.1090/S0273-0979-1989-15750-9](https://doi.org/10.1090/S0273-0979-1989-15750-9).
- L. Blum, F. Cucker, M. Shub, S. Smale, *Complexity and Real Computation*, Springer (1998), [doi:10.1007/978-1-4612-0701-6](https://doi.org/10.1007/978-1-4612-0701-6).
- S. Smale, "Mathematical problems for the next century", *The Mathematical Intelligencer* 20(2) (1998) 7-15, [doi:10.1007/BF03025291](https://doi.org/10.1007/BF03025291).
- M. Shub, S. Smale, "On the intractability of Hilbert's Nullstellensatz and an algebraic version of NP ≠ P?", *Duke Mathematical Journal* 81(1) (1995) 47-54, [doi:10.1215/S0012-7094-95-08105-8](https://doi.org/10.1215/S0012-7094-95-08105-8).

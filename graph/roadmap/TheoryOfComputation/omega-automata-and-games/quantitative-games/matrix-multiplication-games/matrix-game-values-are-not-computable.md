# The value of matrix multiplication games is not computable

No algorithm finds the value of a determined matrix multiplication game from its finite sets of integer matrices, even when the value is known to be $0$ or $1$.

**Theorem.** There is no algorithm that, given finite sets $\mathcal{A}, \mathcal{E}$ of integer matrices for which the [matrix multiplication game](../arena.md) on $(\mathcal{A}, \mathcal{E})$ is [determined with value](../determined-with-value.md) $V \in \{0, 1\}$, decides whether $V = 0$ (Lemma 3 and Theorem 5 of the source). In particular no algorithm computes the value $V$ of determined games on finite sets of integer matrices.

Hence no algorithm computes, from the matrices, a number within less than $1/2$ of $V$, and $V$ is not a computable function of the matrices in computable analysis.

## Depends on

- [Matrix multiplication game arena](../arena.md)
- [Determinacy with a value](../determined-with-value.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Represented spaces, problems and realizers](../../../degrees-and-hierarchies/weihrauch-reducibility/represented-spaces-and-realizers.md):
  for the notion of computability used in computable analysis.

## Proof depends on

- [Halting of two-counter machines reduces to values of integer matrix games](two-counter-machines-reduce-to-matrix-game-values.md): the reduction to games of value $0$ or $1$.
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): undecidability of halting from zero counters.

## Remarks

The source's claims beyond the statement above.

Already with Adam trivial, deciding $V \le \alpha$ for given finite sets of non-negative rational matrices and $\alpha \in \mathbb{Q}_+$ is undecidable (Theorem 2, Section 3, p. 5 of the arXiv version). With Adam's set equal to $\{I\}$, the value is the [joint spectral radius](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-radius-eigenvalue-location-and-spectral-variation/joint-spectral-radius-and-switched-systems/joint-spectral-radius-of-a-finite-matrix-family.md) of Eve's set, and [whether that radius is at most $1$ is undecidable](../../../undecidable-problems/matrix-and-dynamical-systems/boundedness-of-matrix-products/boundedness-of-all-products-of-two-matrices-is.md). The source describes the decidability of whether it is below $1$ as unknown (p. 5).

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", *33rd Symposium on Theoretical Aspects of Computer Science (STACS 2016)*, Leibniz International Proceedings in Informatics 47, 2016, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11); numbering of arXiv:1506.04885v3: Theorem 5 with Lemma 3 (simulation of two-counter machines by integer matrices) and its proof sketches in the appendix, and Theorem 2 (the joint spectral radius case) in Section 3.

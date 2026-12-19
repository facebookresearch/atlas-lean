# Interpretability by equations reduces the Diophantine problem

Let $\mathcal A$ be [interpretable by equations](interpretability-by-equations.md) in $\mathcal M$, both finitely generated in finite languages. There is a polynomial-time algorithm that turns every finite system of equations $S(\mathbf x)$ over $\mathcal A$ into a finite system $S^\ast(\mathbf y, \mathbf z)$ over $\mathcal M$ such that $S$ has a solution in $\mathcal A$ if and only if $S^\ast$ has one in $\mathcal M$; more precisely, the solutions of $S$ are exactly the images $\varphi(\mathbf b)$ of the solutions $(\mathbf b, \mathbf c)$ of $S^\ast$. Consequently the Diophantine problem in $\mathcal A$ is Karp reducible to that in $\mathcal M$, and if it is undecidable in $\mathcal A$ it is undecidable in $\mathcal M$.

## Depends on

- [Diophantine sets and interpretability by equations](interpretability-by-equations.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

The source quotes the lemma from Garreta, Miasnikov and Ovchinnikov (its reference [GMO]) without proof and derives the consequence as Corollary 1; a good expansion cites and states their proof.

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, 2026, pp. 1–14, doi:10.1142/S0218196726400096; read as arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>, in the numbering of that version: Section 3.2, Lemma 4 (quoted from Garreta, Miasnikov and Ovchinnikov) and Corollary 1.

# The number of triangulations of an algorithmically unrecognizable 4-manifold is not computable

Let $M_0$ be a fixed compact piecewise linear (PL) $4$-manifold. Suppose no algorithm decides, given a finite triangulation $T$ of a PL manifold $M$, whether $M$ is PL homeomorphic to $M_0$. The algorithm would have to halt and answer correctly on every such input, with no requirement on inputs outside that promise.

**Theorem (Nabutovsky and Ben-Av).** No algorithm computes $s_{M_0}(N)$ for every positive integer $N$. Here $s_{M_0}(N)$ counts, up to simplicial isomorphism, the finite complexes PL homeomorphic to $M_0$ with at most $N$ nonempty simplices in total, across all dimensions.

## Depends on

- [Compact space](../../topological-spaces/compact-space.md)
- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Simplicial isomorphism of finite complexes](simplicial-isomorphism.md)
- [PL homeomorphism of finite simplicial complexes](pl-homeomorphism-of-complexes.md)
- [Algorithmic recognition problem for a manifold](recognition-problem-for-a-manifold.md), in the PL version
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Cumulative triangulation count of a compact PL 4-manifold](pl-triangulation-count.md)
- [Turing computable equals recursive](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md), for computability of the numerical function

## Proof depends on

- [Listing finite simplicial complexes of a given size](listing-complexes-of-given-size.md), for finiteness up to isomorphism at each size
- [The Alexander–Newman theorem on stellar moves](alexander-newman-stellar-moves.md)
- [Simplicial isomorphism of finite complexes is decidable](deciding-simplicial-isomorphism.md)

## Remarks

The source's claims beyond the statement above. Nabutovsky and Ben-Av (p. 3) cite Markov's unrecognizability result and describe an example diffeomorphic to the $4$-sphere with $46$ handles of index two attached. On p. 5 they identify the count for that example with the partition function in Equation (2) at $\hat\lambda_0=\hat\lambda_4=\Delta\lambda_0=0$, $\hat N_4=N$ and $\Delta\lambda_4=\infty$, and claim noncomputability for the partition function. The two size conditions must be distinguished: the penalty in Equation (2) singles out $N_4=N$, where $N_4$ counts only four-simplices, whereas the bound before Equation (1) is on the total number of simplices. The statement above concerns only the latter count.

## Sources

- A. Nabutovsky and R. Ben-Av, [*Noncomputability arising in dynamical triangulation model of four-dimensional quantum gravity*](https://arxiv.org/pdf/hep-lat/9208014v1), Communications in Mathematical Physics 157 (1993), 93–98, pp. 2–5 of the linked version: the triangulation convention on p. 2, the recognition problem on pp. 3–4, the count before Equation (1) on p. 4, and Proposition 2, its proof and Equation (2) on p. 5.

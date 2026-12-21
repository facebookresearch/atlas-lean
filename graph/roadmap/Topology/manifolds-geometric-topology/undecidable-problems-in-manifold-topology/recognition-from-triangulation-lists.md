# Bounded triangulation lists reduce PL recognition to simplicial isomorphism

Fix a piecewise-linear manifold $M_0$. Suppose an algorithm takes any nonnegative integer $N$ and returns a finite list containing exactly the simplicial isomorphism classes of finite abstract simplicial complexes with at most $N$ nonempty simplices whose geometric realizations are piecewise-linearly homeomorphic to $M_0$. The list is given by representatives and may repeat a class. Suppose also that an algorithm decides simplicial isomorphism of finite abstract simplicial complexes, where an isomorphism is a vertex bijection mapping the family of simplices of one complex onto that of the other. Then the PL recognition problem for $M_0$ is decidable: for an input triangulation $T$ of a PL manifold, generate the list at the number of nonempty simplices of $T$ and accept exactly when some listed complex is simplicially isomorphic to $T$.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Algorithmic recognition problem for a manifold](recognition-problem-for-a-manifold.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Nabutovsky and R. Ben-Av, "Noncomputability arising in dynamical triangulation model of four-dimensional quantum gravity", Communications in Mathematical Physics 157(1):93–98 (1993), doi:10.1007/BF02098020; arXiv:hep-lat/9208014v1, pp. 3–4, proof of Proposition 1, recognition step.

# Extendability of maps into (k−1)-connected targets is undecidable when the source has dimension 2k

For each $k \ge 2$, deciding whether a simplicial map from a subcomplex $A \subseteq X$ to a $(k-1)$-connected complex $Y$ extends continuously to $X$ is undecidable when $\dim X = 2k$, even with the target fixed or with the pair $(X, A)$ fixed; it is decidable when $\dim X \le 2k - 1$.

The *extension problem* takes as input finite simplicial complexes $A \subseteq X$ and $Y$ and a simplicial map $f : A \to Y$, and asks whether there is a continuous map $\bar{f} : X \to Y$ with $\bar{f}|_A = f$. A space is $(k-1)$-*connected* if its homotopy groups $\pi_i$ vanish for $i \le k - 1$.

**Theorem (Čadek–Krčál–Matoušek–Vokřínek–Wagner).** Let $k \ge 2$ be fixed.

1. *Fixed target.* There is a fixed $(k-1)$-connected finite simplicial complex $Y = Y_k$ such that no algorithm decides, for given finite simplicial complexes $A \subseteq X$ with $\dim X = 2k$ and a simplicial map $f : A \to Y$, whether $f$ extends to a continuous map $X \to Y$. For $k$ even, $Y_k$ can be taken to be the sphere $S^k$.
2. *Fixed source.* There are fixed finite simplicial complexes $A = A_k \subseteq X = X_k$ with $\dim X = 2k$ such that no algorithm decides, for a given $(k-1)$-connected finite simplicial complex $Y$ and a simplicial map $f : A \to Y$, whether $f$ extends to a continuous map $X \to Y$.

Conventions: by companion results of the same group of authors, for $(k-1)$-connected $Y$ the extension problem is decidable when $\dim X \le 2k - 1$, and in polynomial time for fixed $k$, so the dimension bound $2k$ is sharp.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Topological space](../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../topological-spaces/continuous-map.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Extension to an even-dimensional sphere realizes symmetric quadratic systems](even-sphere-extension-realizes-symmetric-quadratic-systems.md)
- [Extension to a wedge of two odd-dimensional spheres realizes skew quadratic systems](odd-sphere-wedge-extension-realizes-skew-quadratic-systems.md)
- [A fixed mapping-cylinder pair realizes quadratic systems](fixed-mapping-cylinder-pair-realizes-quadratic-systems.md)

## Expansion

The fixed-target reductions turn the degrees of maps on a wedge of spheres into integer unknowns. For even $k$, the coefficients of one infinite-order Whitehead square give the symmetric quadratic equations. For odd $k$, the mixed Whitehead product in a wedge of two spheres gives the skew equations, and doubling the input coefficients kills the self-product terms. The fixed-source reduction instead attaches cells to the target to encode the coefficients while keeping the classes that record the equations integrally independent. To obtain the undecidability theorem, one must also establish undecidability for the two restricted forms of quadratic systems and construct the finite simplicial instances effectively, preserving extendability, source dimension, and the required fixed target or pair.

## Sources

- Martin Čadek, Marek Krčál, Jiří Matoušek, Lukáš Vokřínek and Uli Wagner, *Extendability of continuous maps is undecidable*, Discrete Comput. Geom. 51 (2014), no. 1, 24–66, https://doi.org/10.1007/s00454-013-9551-8, read in the copy arXiv:1302.2370v1: the statement is Theorem 1.1 there, the decidable range is recalled in its abstract and introduction, and the outline of the proof ("Outline of the proof of Theorem 1.1") follows that theorem in Section 1.

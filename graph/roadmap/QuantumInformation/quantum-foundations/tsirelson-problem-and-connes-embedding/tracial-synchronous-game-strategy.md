# Tracial synchronous strategy for a nonlocal game

Let $G$ be a two-player one-round nonlocal game with a finite nonempty question set $X$ and a finite nonempty answer set $A$, both shared by the two players. A tracial synchronous strategy consists of a unital von Neumann algebra $\mathcal M$ on a nonzero separable complex Hilbert space $H$, a normal tracial state $\tau$ on $\mathcal M$, and a projective measurement $(P_x^a)_{a\in A}$ in $\mathcal M$ for each $x\in X$. Here $\mathcal M$ is a weak-operator-closed algebra of bounded operators on $H$ containing the identity $1$ and closed under adjoints. The functional $\tau:\mathcal M\to\mathbb C$ is complex linear, satisfies $\tau(1)=1$ and $\tau(U^*U)\ge 0$ for every $U\in\mathcal M$, and satisfies $\tau(UV)=\tau(VU)$ for every $U,V\in\mathcal M$. Normality means that for every sequence $(Q_j)_{j\ge 1}$ of pairwise orthogonal projections in $\mathcal M$, the trace of their sum is the sum of their traces, where the operator sum converges on every vector in $H$. For each $x\in X$, the $P_x^a$ are pairwise orthogonal self-adjoint projections with $\sum_{a\in A}P_x^a=1$. For questions $(x,y)\in X\times X$ and answers $(a,b)\in A\times A$, the conditional answer probability is $\tau(P_x^aP_y^b)$. The strategy is finite-dimensional when $H$ is finite-dimensional.

## Depends on

- [Two-player nonlocal games: classical and entangled values](../two-player-nonlocal-games-classical-and-entangled-values.md)

## Proof depends on

None.

## Sources

- H. Mousavi, S. S. Nezhadi and H. Yuen, "Nonlocal games, compression theorems, and the arithmetical hierarchy", STOC 2022, doi:10.1145/3519935.3519949, arXiv:2110.04651v2, Section 1.3, p. 18; Section 2.1, p. 20; and Section 2.4, p. 26.

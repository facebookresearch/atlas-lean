# Unoriented and oriented smooth cobordism rings

Two closed smooth $n$-manifolds are cobordant if their disjoint union is diffeomorphic to the boundary of a compact smooth $(n + 1)$-manifold. Disjoint union and Cartesian product make the cobordism classes of closed (unoriented or oriented) manifolds into graded rings $\Omega_*^O$ and $\Omega_*^{SO}$.

Fix an integer $n \ge 0$.

1. (**Unoriented cobordism.**) Two compact smooth $n$-manifolds without boundary $M_1, M_2$ are **unorientedly cobordant** ($M_1 \sim_O M_2$) if there exists a compact smooth $(n + 1)$-manifold with boundary $W$ such that $\partial W \cong M_1 \sqcup M_2$. Reflexivity uses $M \times [0, 1]$, and transitivity uses smooth collar neighborhoods (a smooth strengthening of the topological collar theorem) to glue two cobordisms along a common boundary component. The set of equivalence classes $\Omega_n^O$ is an $\mathbb{F}_2$-vector space under disjoint union, and Cartesian product makes $\Omega_*^O = \bigoplus_{n \ge 0} \Omega_n^O$ a commutative graded $\mathbb{F}_2$-algebra.
2. (**Oriented cobordism.**) Two closed oriented smooth $n$-manifolds $M_1, M_2$ are **orientedly cobordant** ($M_1 \sim_{SO} M_2$) if there exists a compact oriented smooth $(n + 1)$-manifold with boundary $W$ whose induced boundary orientation satisfies $\partial W \cong M_1 \sqcup (-M_2)$, where $-M_2$ has the reversed orientation. Disjoint union and product make $\Omega_*^{SO} = \bigoplus_{n \ge 0} \Omega_n^{SO}$ a graded-commutative ring with $-[M] = [-M]$.

## Depends on

- [Collar neighborhood theorem (topological form)](../../topological-collar-neighborhood-of-smoot.md)

## Proof depends on

- [Collar neighborhood theorem (topological form)](../../topological-collar-neighborhood-of-smoot.md)

## Sources

- R. Thom, [*Quelques propriétés globales des variétés différentiables*](https://doi.org/10.1007/BF02566923), Comment. Math. Helv. 28 (1954), 17–86, Ch. IV.
- R. E. Stong, [*Notes on Cobordism Theory*](https://doi.org/10.1515/9781400879977), Princeton University Press, 1968, Ch. II, pp. 13–22.
- M. W. Hirsch, [*Differential Topology*](https://doi.org/10.1007/978-1-4684-9449-5), Springer GTM 33, 1976, Ch. 4, §4.6, Theorem 6.1 (existence and uniqueness of smooth collar neighborhoods).
- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press, 1974, Ch. 17.

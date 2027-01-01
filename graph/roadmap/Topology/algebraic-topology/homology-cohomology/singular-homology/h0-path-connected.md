# For a nonempty path-connected space $X$, the zeroth singular homology $H_0(X)$ is isomorphic to $\mathbb{Z}$

Let $X$ be a nonempty path-connected topological space. Then $H_0(X) \cong \mathbb{Z}$. More precisely, the homomorphism $\varepsilon\colon C_0(X) \to \mathbb{Z}$, $\sum_i n_i \sigma_i \mapsto \sum_i n_i$, induces an isomorphism $H_0(X) \to \mathbb{Z}$.

## Proof sketch

Since $X$ is nonempty, $\varepsilon$ is surjective. Each $0$-chain is a cycle. By the definition of the singular boundary map, a $1$-simplex $\tau$ has $\partial\tau = \tau(1) - \tau(0)$, so $\varepsilon \circ \partial = 0$. Conversely, let $\sum n_i \sigma_i$ have $\sum n_i = 0$, and fix $x_0 \in X$. Path-connectedness gives paths $\tau_i$ from $x_0$ to the point $\sigma_i$. Then $\partial(\sum n_i \tau_i) = \sum n_i \sigma_i - (\sum n_i) x_0 = \sum n_i \sigma_i$. Hence $\ker \varepsilon = \operatorname{im} \partial_1$, and the first isomorphism theorem gives $H_0(X) = C_0(X)/\operatorname{im}\partial_1 \cong \mathbb{Z}$.

## Depends on

- [Path-connected space](../../../general-topology/connectedness/path-connected-space.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Integral singular homology](../hurewicz-theorem/integral-homology.md)

## Proof depends on

- [First isomorphism theorem for groups](../../../../GroupTheory/group-basics/first-isomorphism-groups.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/AlgebraicTopology/SingularHomology/HomologyZero.lean`, lines 40–53 (augmentation and its isomorphism for path-connected spaces, here with coefficients in $\mathbb{Z}$), and `Mathlib/AlgebraicTopology/SimplicialSet/Homology/HomologyZero.lean`, lines 113–121 (action on vertices).

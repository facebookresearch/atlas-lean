# Transport of an integral element through a commuting square

Let $S$ be an associative unital algebra over a commutative ring $R$, and let $U$ be an associative unital algebra over a commutative ring $T$, in each case with central scalars. Write $i:R\to S$ and $j:T\to U$ for the structure maps. Suppose the unital ring homomorphisms $\varphi:R\to T$ and $\psi:S\to U$ satisfy $j\circ\varphi=\psi\circ i$. If $a\in S$ is integral over $R$, then $\psi(a)$ is integral over $T$. Neither homomorphism in the square needs to be injective.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.36.1 (Tag 00GI)](https://stacks.math.columbia.edu/tag/00GI), for the mapped monic equation in the commutative setting. The pinned transport theorem allows the indicated commuting square with possibly noncommutative target algebras.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegral.map_of_comp_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean#L146 "IsIntegral.map_of_comp_eq").

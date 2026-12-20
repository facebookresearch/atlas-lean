# Integral elements map to integral elements in a commutative square

Let $R$ and $T$ be commutative rings with identity. Let $S$ be an $R$-algebra and $U$ a $T$-algebra, both rings with identity but not necessarily commutative. Their unital structure maps $i:R\to S$ and $j:T\to U$ have central images. Suppose that unital ring homomorphisms $\varphi:R\to T$ and $\psi:S\to U$ satisfy

$$
j\circ\varphi=\psi\circ i.
$$

If $s\in S$ is integral over $R$, then $\psi(s)$ is integral over $T$. Here integrality means being a root of a monic polynomial over the indicated base ring, with coefficients evaluated through its structure map. No map in the square is required to be injective or surjective.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegral.map_of_comp_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean#L146-L152), [IsIntegral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Defs.lean#L37-L54) and [Algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94-L98).

# Gluing holomorphic functions on conjugate products

Let $U\subseteq\mathbb C^n$ be a nonempty connected open set covered by open polydiscs $P_i\subseteq U$ for $i\in I$. Write $P_i^*=\{\bar z:z\in P_i\}$. Suppose that $F_i:P_i\times P_i^*\to\mathbb C$ is holomorphic for each $i$ and that for all $i,j\in I$,

$$
F_i(z,\bar z)=F_j(z,\bar z)\qquad(z\in P_i\cap P_j).
$$

Then the set

$$
V=\bigcup_{i\in I}(P_i\times P_i^*)
$$

is a connected open neighborhood of $\{(z,\bar z):z\in U\}$. There is exactly one holomorphic function $F:V\to\mathbb C$ whose restriction to each $P_i\times P_i^*$ is $F_i$.

## Depends on

- [Open polydiscs](../../../../../Analysis/complex-analysis/several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/dolbeault-exactness-on-product-discs/possibly-unbounded-polydisc.md)
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Preconnectedness of convex sets](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/preconnectedness-of-convex-sets.md)
- [Uniqueness on the conjugate diagonal](conjugate-diagonal-uniqueness.md)

## Expansion

Check the domain convention in Proposition 3.1.5. Distinguish equality of the traces from equality on the entire overlap.

## Sources

Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §3.1, Definition 3.1.1, p. 104, and Proposition 3.1.5, p. 107. For the complexification setting only. The gluing statement is derived here.

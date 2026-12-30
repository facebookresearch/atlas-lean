# Entropy of automata that permute symbols along a fixed layer

Let $d\ge1$, let $A$ and $\Sigma$ be finite alphabets with $|\Sigma|\ge2$, and let $K$ be a finite nonempty set. For every $c\in A^{\mathbb Z^d}$ let $f_c$ be a permutation of $\mathbb Z^d\times K$. Suppose that there are $\rho\ge0$ and maps $\varphi,\psi:A^{[-\rho,\rho]^d}\times K\to[-\rho,\rho]^d\times K$ such that for all $c$, $v$ and $k$

$$
f_c(v,k)=(v+u,k')\ \text{ with }(u,k')=\varphi(\sigma_v(c)|_{[-\rho,\rho]^d},k),
$$

and likewise for $f_c^{-1}$ with $\psi$. For $w\in\Sigma^{\mathbb Z^d\times K}$ put

$$
F(c,w)=(c,\,w\circ f_c^{-1}).
$$

So the symbol at the place $s$ moves to the place $f_c(s)$, and the layer $c$ does not change. Then:

1. $F$ is a reversible [cellular automaton](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) on $(A\times\Sigma^K)^{\mathbb Z^d}$, and a local rule of $F$ can be computed from $\varphi$ and $\psi$.
2. Let $i(f_c)\in\{0,1,2,\dots,\infty\}$ be the number of the infinite orbits of $f_c$. The topological entropy of $F$ is

$$
h(F)=\log_2|\Sigma|\cdot\sup_{c\in A^{\mathbb Z^d}}i(f_c).
$$

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)

## Proof depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md), for the compactness of the space of configurations

## Related results

- [Moving symbols along the paths of a path rule, with and without a twist](moving-symbols-along-paths-with-and-without-a-twist.md), for two examples

## Expansion

The upper bound can also be taken from an inequality of Bowen for the entropy of a factor map and its fibres. A source check looks for it with an exact place; the proof here counts patterns and does not use it.

## Sources

- The statement and its proof are derived here.

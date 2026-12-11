# Kauffman bracket state-sum polynomial

The Kauffman bracket of a nonempty unoriented link diagram $D$ is the Laurent polynomial in $\mathbb{Z}[A, A^{-1}]$ summed over all $2^{c(D)}$ smoothing states, and admits an equivalent unnormalized $q$-variable form under $q = -A^{-2}$.

Let $D$ be a nonempty link diagram with $c = c(D)$ crossings. The *normalized Kauffman bracket* $\langle D \rangle_A \in \mathbb{Z}[A, A^{-1}]$ is defined by the state sum

$$
\langle D \rangle_A = \sum_{\alpha \in \{0,1\}^c} A^{c - 2|\alpha|} (-A^2 - A^{-2})^{k(\alpha) - 1}.
$$

It is uniquely characterized by the three local bracket axioms:

1. $\langle \bigcirc \rangle_A = 1$ for a single crossingless circle;
2. $\langle D \sqcup \bigcirc \rangle_A = (-A^2 - A^{-2}) \langle D \rangle_A$ for adding a disjoint crossingless circle;
3. $\langle D \rangle_A = A \langle D_0 \rangle_A + A^{-1} \langle D_1 \rangle_A$, where $D_0$ and $D_1$ replace a chosen crossing of $D$ by its $0$- and $1$-smoothing.

For categorification in the variable $q$, the *unnormalized $q$-Kauffman bracket* $\langle D \rangle_q \in \mathbb{Z}[q, q^{-1}]$ is defined for every link diagram $D$ (including the empty diagram with $\langle \emptyset \rangle_q = 1$) by

$$
\langle D \rangle_q = \sum_{\alpha \in \{0,1\}^c} (-q)^{|\alpha|} (q + q^{-1})^{k(\alpha)},
$$

satisfying $\langle \bigcirc \rangle_q = q + q^{-1}$, $\langle D \sqcup \bigcirc \rangle_q = (q + q^{-1}) \langle D \rangle_q$, and $\langle D \rangle_q = \langle D_0 \rangle_q - q \langle D_1 \rangle_q$. Under the substitution $q = -A^{-2}$ (so $-A^2 - A^{-2} = q + q^{-1}$ and $A^{-2} = -q$), the two brackets satisfy $(q + q^{-1}) \langle D \rangle_A = A^c \langle D \rangle_q$ for every nonempty diagram $D$.

## Depends on

- [Kauffman smoothing states of a link diagram](kauffman-smoothing-states.md)

## Proof depends on

None.

## Sources

- L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), no. 3, 395-407, Section 2, Proposition 2.1, [doi:10.1016/0040-9383(87)90009-7](https://doi.org/10.1016/0040-9383(87)90009-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 2, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 3, pp. 26-29, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).

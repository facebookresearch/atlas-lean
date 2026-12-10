# Long exact sequence of homotopy groups of a Serre fibration

For a Serre fibration $p \colon E \to B$ with basepoint $b_0 \in B$, nonempty fiber $F = p^{-1}(b_0)$, and basepoint $x_0 \in F$, the projection induces isomorphisms $p_* \colon \pi_q(E, F, x_0) \xrightarrow{\sim} \pi_q(B, b_0)$ for all $q \ge 1$, yielding a natural long exact sequence of homotopy groups.

Let $p \colon E \to B$ be a Serre fibration, let $b_0 \in B$, and choose $x_0 \in F = p^{-1}(b_0)$ with inclusion $i \colon F \hookrightarrow E$. Assume $B$ is path-connected (or restrict to the path component of $b_0$ in $B$ so every element of $\pi_0(B)$ is hit when stating surjectivity at $\pi_0$). Then:

1. For every integer $q \ge 1$, the map $p_* \colon \pi_q(E, F, x_0) \to \pi_q(B, b_0)$ is an isomorphism (bijection for $q = 1$, group isomorphism for $q \ge 2$).
2. Composing the inverse of $p_*$ with the boundary map $\partial \colon \pi_q(E, F, x_0) \to \pi_{q-1}(F, x_0)$ of the pair $(E, F)$ yields a natural long exact sequence

$$
\cdots \longrightarrow \pi_q(F, x_0) \xrightarrow{\;i_*\;} \pi_q(E, x_0) \xrightarrow{\;p_*\;} \pi_q(B, b_0) \xrightarrow{\;\partial\;} \pi_{q-1}(F, x_0) \longrightarrow \cdots
$$

ending in

$$
\cdots \longrightarrow \pi_1(F, x_0) \xrightarrow{\;i_*\;} \pi_1(E, x_0) \xrightarrow{\;p_*\;} \pi_1(B, b_0) \xrightarrow{\;\partial\;} \pi_0(F, x_0) \xrightarrow{\;i_*\;} \pi_0(E, x_0) \xrightarrow{\;p_*\;} \pi_0(B, b_0),
$$

where exactness at the pointed sets $\pi_0$ means the image of each arrow equals the preimage of the basepoint component under the next arrow, and $\partial$ at $\pi_1(B, b_0)$ is determined by the fiber-transport action of $\pi_1(B, b_0)$ on $\pi_0(F)$.

## Depends on

- [Serre fibrations](../../homotopy-theory/serre-fibration.md)
- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)
- [Long exact sequence of homotopy groups of a pair](../../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)

## Proof depends on

- [Serre fibrations](../../homotopy-theory/serre-fibration.md)
- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)
- [Long exact sequence of homotopy groups of a pair](../../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.2, Theorem 4.41, pp. 376–377.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, Chapter 9, Section 3, p. 68.

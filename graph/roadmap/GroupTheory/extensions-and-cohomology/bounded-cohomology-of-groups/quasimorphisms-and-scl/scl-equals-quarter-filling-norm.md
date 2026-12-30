# Stable commutator length equals one quarter of the filling norm

Let $G$ be a [group](../../../group-basics/group.md) and let $a$ be an element of the [commutator subgroup](../../../commutators-and-engel-conditions/commutator-subgroup.md) $[G,G]$. With the [Gersten boundary norm](gersten-boundary-norm.md), put

$$
\operatorname{fill}(a)=\lim_{n\to\infty}\frac{\|a^n\|_B}{n}.
$$

Then the [stable commutator length](commutator-length-and-stable-commutator-length.md) of $a$ satisfies

$$
\mathrm{scl}_G(a)=\frac14\operatorname{fill}(a).
$$

## Depends on

- [Gersten boundary norm](gersten-boundary-norm.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)
- [Group](../../../group-basics/group.md)
- [Commutator subgroup](../../../commutators-and-engel-conditions/commutator-subgroup.md)

## Proof depends on

- [Gersten boundary norm](gersten-boundary-norm.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)
- [Gersten boundary norm duality](gersten-norm-duality.md)
- [Homogenization of a quasimorphism](homogenization-of-a-quasimorphism.md)
- [Bavard's commutator identity for the defect of a homogeneous quasimorphism](bavard-commutator-defect-identity.md)

## Expansion

For $g,h\in G$, write $[g]$ for the basis $1$-chain at $g$ and $[g\mid h]$ for the triangle with directed edges $01,12,02$ labelled $g,h,gh$, respectively. Its boundary is $[g]+[h]-[gh]$. An integral $2$-chain is a finite integer linear combination of these triangles, and $\|\cdot\|_1$ is the sum of the absolute values of its coefficients.

- **Surface realization** (stated without proof in Calegari, 2009, proof of Lemma 2.69, p. 35, after Example 1.4, p. 3). For every positive integer $n$ and integral $2$-chain $A$ with $\partial A=n[a]$, there is a compact oriented surface $S$, possibly disconnected, made of $\|A\|_1$ triangles with matching edge directions and labels. Vertex and edge identifications are allowed. The signed sum $A_S$ of the triangles, with signs given by the orientation of $S$, equals $A$, with $\|A_S\|_1=\|A\|_1$. The $n$ boundary edges all carry $a$ in the boundary orientation. On each component $T$, the labels induce a homomorphism $\pi_1(T)\to G$ sending each oriented boundary loop of $d$ edges to a conjugate of $a^d$.
- **Surface comparison** (Calegari, 2009, Theorem 1.14 and Lemma 2.10, cited in the proof of Lemma 2.69, p. 35). For any such realization, let $\chi$ denote Euler characteristic and put $\chi^-(S)=\sum_T\min\{\chi(T),0\}$ over the connected components of $S$. This equals $\chi(S)$ when $S$ has no disk or sphere components. The bounds are

    $$
    \frac{\|A_S\|_1}{n}\ge\frac{-2\chi^-(S)}{n}\ge 4\,\mathrm{scl}_G(a).
    $$

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Definition 2.67 and Lemma 2.69, pp. 34–35.

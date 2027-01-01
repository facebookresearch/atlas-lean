# Distance from the constant one to the span of translation differences

Let $G$ be a finitely generated group. In the space of bounded real functions on $G$, let $W(G)$ be the real span of all differences $f-R_g f$, where $(R_g f)(x)=f(xg)$. Suppose the coinvariant space $Q(G)=\ell^\infty(G,\mathbb R)/W(G)$ is nonzero. Then the constant function $1$ satisfies

$$
\inf_{w\in W(G)}\|1-w\|_\infty=1,
\qquad \|1-w\|_\infty=\sup_{x\in G}|1-w(x)|.
$$

## Depends on

- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Coinvariants of bounded real functions on a group](coinvariants-of-bounded-real-functions.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Word balls of a finite generating family are finite](../../growth-types-and-exponential-growth/generators-and-growth-functions/finite-word-length-le.md)

## Expansion

- Identify the translation differences with boundaries in degree zero of the uniformly finite chain complex for a word metric. Relate finite sums of differences to bounded coefficients on pairs a bounded distance apart.
- Starting from a boundary uniformly bounded below by a positive constant, separate the rescaling and rounding estimate from the construction of integral tails. Bound the number of contributions at each vertex by the size of a word ball of fixed radius.
- Use the tails to fill arbitrary bounded zero-chains. Explain why this rules out a translation sum within distance strictly less than one of the constant function.

## Sources

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), proof of Theorem 2.2.13, p. 84, using Theorem 2.2.11, p. 79, Theorem 2.2.15 and Lemma 2.2.16, pp. 80–83.

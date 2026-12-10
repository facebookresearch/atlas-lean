# Left-invariant mean on a group

Let $G$ be a group and let $\ell^\infty(G,\mathbb{R})$ be the space of bounded real-valued functions on $G$, with $G$ acting by $(g\cdot f)(x)=f(g^{-1}x)$. A **left-invariant mean** on $G$ is an $\mathbb{R}$-linear map $m:\ell^\infty(G,\mathbb{R})\to\mathbb{R}$ such that

1. $m(1)=1$ for the constant function $1$;
2. $m(f)\ge0$ whenever $f\ge0$ pointwise;
3. $m(g\cdot f)=m(f)$ for all $g\in G$ and $f\in\ell^\infty(G,\mathbb{R})$.

## Remarks

Löh (Definition 2.1.11) calls $G$ amenable when it admits a left-invariant mean, an $\mathbb{R}$-linear map $m : \ell^\infty(G, \mathbb{R}) \to \mathbb{R}$ with normalisation, positivity and left-invariance. Here the topology of $G$, if it has one, plays no part: every bounded function counts.

Löh uses the right-translation action $(g\cdot f)(h)=f(hg)$ and calls means invariant under this action left-invariant. Existence is equivalent under the two conventions ([equivalence of the conventions](nonempty-left-invariant-mean-iff.md)): if $m$ is invariant under right translation, then $f\mapsto m(f\circ\iota)$, with $\iota(x)=x^{-1}$, is left-invariant for the action used here, and conversely.

## Background

- [Amenable group (Følner condition)](is-amenable.md): amenability through the Følner condition.

## Sources

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Example 1.1.9, p. 8, and Definition 2.1.11, p. 72.

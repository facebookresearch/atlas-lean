# Column heights of a finite staircase

Let $n\ge2$ and let $D\subseteq\mathbb N^n$ be a finite exponent staircase. Write an exponent as $(j,\gamma)$, where $j$ is its first coordinate. For each tail $\gamma\in\mathbb N^{n-1}$ put

$$h_D(\gamma)=\#\{j\in\mathbb N:(j,\gamma)\in D\}.$$

The column consists of the first $h_D(\gamma)$ nonnegative integers: $(j,\gamma)\in D$ exactly when $0\le j<h_D(\gamma)$. The tails of the nonempty columns form a staircase. Decreasing a positive tail coordinate by one cannot decrease the column height.

## Depends on

- [Finite exponent staircases and their outside corners](staircases-and-corners.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [Finite exponent staircases and their outside corners](staircases-and-corners.md)

## Expansion

Formalize the first-coordinate interval and the predecessor comparison for its height in Lederer, §3, Lemmas 1–3, p. 7.

## Sources

- Mathias Lederer, [*The vanishing ideal of a finite set of closed points in affine space*](https://arxiv.org/pdf/math/0604133v2), J. Pure Appl. Algebra 212 (2008), 1116–1133; arXiv:math/0604133v2, §3, Lemmas 1–3 and their proofs, p. 7.

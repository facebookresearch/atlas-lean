# Good functions exist on a regular irreducible finitely optimal set

Let $\Gamma$ be finitely optimal for a continuous cost $c$ and regular and irreducible on an open interval $I$. Then there is a $\Gamma$-good function, in the sense of the page on [finitely optimal sets and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md).

## Depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)

## Proof depends on

- [Good functions exist on finite subsets of a regular finitely optimal set](good-functions-on-finite-subsets.md)
- [Propagation of bounds for good functions](propagation-of-bounds-for-good-functions.md)

## Proof route

The proof chooses pairs $(x_k, y_k^\pm) \in \Gamma$ whose intervals $]y_k^-, y_k^+[$ cover $I$ in an overlapping chain, normalizes good functions by subtracting affine functions so that $\psi(y_0^\pm) = 0$, propagates bounds along the chain with the bound lemma to get compact intervals $K_y$, $y \in Y_\Gamma$, and concludes by Tychonoff's theorem and the finite intersection property of the closed sets of $G$-good functions in $\prod_y K_y$. Points of $Y_\Gamma$ inside $I$ get their intervals from the second part of the bound lemma. A point $b \in Y_\Gamma$ at an endpoint of $I$, which occurs when the convex hull of $Y_\Gamma$ is not open, gets its interval from the first part: there is $(x, b) \in \Gamma$ with $x \in I$, so $b \ne x$ and $\Gamma_x \ne \{x\}$, and regularity gives $y' \in \Gamma_x$ on the other side of $x$; the open interval between $y'$ and $b$ contains $x$, so it meets an interval $]y_k^-, y_k^+[$ of the chain, and the first part of the bound lemma applied to $(x_k, y_k^\pm)$ and $(x, y'), (x, b)$ bounds $\psi(b)$. The compactness step uses that each set of $G$-good functions in $\prod_y K_y$ is closed in the product topology, being defined by the finitely many conditions of $G$-goodness, which involve only the values of $\psi$ on the finite set $Y_G$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.2, Lemma A.14 and its proof.

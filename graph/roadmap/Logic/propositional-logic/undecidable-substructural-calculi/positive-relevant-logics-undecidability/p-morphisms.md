# P-morphisms between sets with a set-valued binary operation

A p-morphism between two sets, each with a binary operation whose values are sets, is a map that preserves the operation and along which every product at an image point is the image of a product at the point.

Let $K$ and $K'$ be sets with operations $\cdot : K \times K \to \mathcal P(K)$ and $\cdot' : K' \times K' \to \mathcal P(K')$. A map $f : K \to K'$ is a *p-morphism* from $(K, \cdot)$ to $(K', \cdot')$ if

- (forth) for all $x, y, z \in K$, if $z \in x \cdot y$, then $f(z) \in f(x) \cdot' f(y)$;
- (back) for all $x \in K$ and $y', z' \in K'$, if $z' \in f(x) \cdot' y'$, then there are $y, z \in K$ with $f(y) = y'$, $f(z) = z'$ and $z \in x \cdot y$.

No condition is placed on sets of normal points.

## Remarks

The source defines: "**Definition 5.2.** Let $(K, \cdot)$ and $(K', \cdot')$ be pairs such that $\cdot : K \times K \to \mathcal P(K)$ and $\cdot' : K' \times K' \to \mathcal P(K')$. A map $f : (K, \cdot) \to (K', \cdot')$ is a *p-morphism* if (forth) if $x \cdot y \ni z$, then $f(x) \cdot' f(y) \ni f(z)$, (back) if $f(x) \cdot' y' \ni z'$, then there are $y, z \in K$ such that $f(y) = y'$, $f(z) = z'$ and $x \cdot y \ni z$." (p. 21), with the footnote "Typically, for Routley–Meyer frames $(K, \cdot, N)$, $(K', \cdot', N')$, one would include conditions on $f$ pertaining to $N, N'$ as well. However, for our purposes, the current definition will do." (footnote 8, p. 21).

## Depends on

None.

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 5.2, Definition 5.2 with footnote 8, p. 21. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).

# P-morphisms between sets with a set-valued binary operation

A p-morphism between two sets, each with a binary operation whose values are sets, is a map that preserves the operation and along which every product at an image point is the image of a product at the point.

Let $K$ and $K'$ be sets with operations $\cdot : K \times K \to \mathcal P(K)$ and $\cdot' : K' \times K' \to \mathcal P(K')$. A map $f : K \to K'$ is a *p-morphism* from $(K, \cdot)$ to $(K', \cdot')$ if

- (forth) for all $x, y, z \in K$, if $z \in x \cdot y$, then $f(z) \in f(x) \cdot' f(y)$;
- (back) for all $x \in K$ and $y', z' \in K'$, if $z' \in f(x) \cdot' y'$, then there are $y, z \in K$ with $f(y) = y'$, $f(z) = z'$ and $z \in x \cdot y$.

No condition is placed on sets of normal points.

## Remarks

The source's claims beyond the statement above. The definition is Definition 5.2 (p. 21). A footnote observes that conditions on $f$ concerning the sets $N$ and $N'$ would usually be added for Routley–Meyer frames, and that the source has no need of them (footnote 8, p. 21).

## Depends on

None.

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 5.2, Definition 5.2 with footnote 8, p. 21. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).

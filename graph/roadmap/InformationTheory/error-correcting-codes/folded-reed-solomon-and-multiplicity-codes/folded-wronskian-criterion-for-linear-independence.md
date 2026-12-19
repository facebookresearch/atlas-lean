# Folded and classical Wronskian criteria

Let $f_1,\ldots,f_r$ be polynomials of degree
less than $k$ over a finite field $F$, allowing the zero polynomial. For every nonzero $γ$ of
multiplicative order greater than $k$, the family is linearly independent over $F$ exactly when
the polynomial determinant with entries $f_j(γ^i X)$, $0 ≤ i < r$, is nonzero. If the
characteristic is at least $k$, the same criterion uses the ordinary derivatives of orders
$0,\ldots,r-1$ instead. Both empty determinants are one.

## Sources

- [V. Guruswami and S. Kopparty, *Explicit Subspace Designs* (March 2013, Lemma 10, p. 7; Lemma 12, p. 8)](<https://www.math.utoronto.ca/~swastik/subspace-designs.pdf>). For polynomials of degree below $m$, Lemma 10 states the ordinary criterion when $m$ is strictly smaller than the characteristic, and Lemma 12 states the folded criterion when $m<q$ and the folding element generates the multiplicative group of the field of size $q$. The ordinary boundary $k=\operatorname{char}(F)$ and the empty family are included in the statement requested here. Journal version: Combinatorica 36(2) (2016), 161–185 (not read; unverified). Conference version: FOCS 2013 (not read; unverified).
- [M. A. Forbes and V. Guruswami, *Dimension Expanders via Rank Condensers* (arXiv:1411.7455v1, Construction 2.7, p. 7; Proposition 6.2, p. 14)](<https://arxiv.org/abs/1411.7455v1>). They use order at least $n$ and show that the folded matrix of independent degree-below-$n$ polynomials has nonzero determinant. Here the requested equivalence uses the stricter order hypothesis $k<\operatorname{ord}(\gamma)$.
- [A. Bostan and P. Dumas, *Wronskians and Linear Independence* (arXiv:1301.6598v1, discussion following Theorem 2, p. 2)](<https://arxiv.org/abs/1301.6598v1>), for the positive-characteristic criterion over the field of constants. Journal version: American Mathematical Monthly 117(8) (2010), 722–727 (not read; unverified).
- [S. Srivastava, *Improved List Size for Folded Reed-Solomon Codes* (§5, Lemma 5.1, p. 9)](<https://arxiv.org/abs/2410.09031v1>), arXiv:2410.09031v1 (2024), for the folded criterion only: Lemma 5.1 states it for polynomials of degree below $Rn$ when the folding element generates the multiplicative group of $\mathbb{F}_q$, and refers to Guruswami and Kopparty for the proof. Conference version: SODA 2025, as the arXiv listing states (not read; unverified).

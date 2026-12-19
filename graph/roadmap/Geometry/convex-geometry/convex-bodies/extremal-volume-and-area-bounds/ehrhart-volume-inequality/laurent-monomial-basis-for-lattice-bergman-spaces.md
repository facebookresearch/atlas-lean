# Laurent monomial basis for lattice Bergman spaces

**Lemma (Chapter 8, Lemma 2.1).** Let $n\ge 1$ and let $K\subset\mathbb R^n$ be a compact convex body with nonempty interior, barycenter $0$, and $\operatorname{int}(K)\cap\mathbb Z^n=\{0\}$. Choose a real transport potential $\varphi$ for $K$. On $X=(\mathbb C\setminus\{0\})^n$, put $x_i=\log |z_i|^2$ for the coordinates of $z\in X$ and use the product measure $d\nu=dx\,d\theta$, with $dx$ Lebesgue measure in $x$ and $d\theta$ Haar probability measure in the angular coordinates. For an integer $k\ge 1$, let $H_k$ be the space of holomorphic functions $s$ on $X$ for which

$$ \int_X |s(z)|^2 e^{-k\varphi(x)}\,d\nu(z)<\infty. $$

For the inner product from this weight and measure, the Laurent monomials $z^m=\prod_{i=1}^n z_i^{m_i}$ with $m\in\mathbb Z^n\cap\operatorname{int}(kK)$ form an orthogonal basis of $H_k$, where $kK=\{ky:y\in K\}$. In particular, $H_1$ consists exactly of the constant functions.

## Depends on

- [Lattice-centered body](is-lattice-centered-body.md)
- [Real transport potential for a centered convex body](real-transport-potential-for-a-centered-convex-body.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), preprint, Chapter 8, §2, pp. 221–222, equations (5) and (7), and Lemma 2.1.

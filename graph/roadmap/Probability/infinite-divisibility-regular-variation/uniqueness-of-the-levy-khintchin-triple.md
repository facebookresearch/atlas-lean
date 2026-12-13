# Uniqueness of the Lévy–Khintchin triple

Let $\mu$ be an infinitely divisible probability measure on $\mathbb R$. If $(\gamma, \sigma, \nu)$ and $(\gamma', \sigma', \nu')$ both represent its characteristic function as in the [Lévy–Khintchin representation](levy-khintchin.md), with the truncation $\mathbf 1_{\{|x| \le 1\}}$, then $\gamma = \gamma'$, $\sigma = \sigma'$ and $\nu = \nu'$.

## Depends on

- [Lévy–Khintchin representation on the real line](levy-khintchin.md): the representation and its triples.

## Proof depends on

- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-processes-and-functional-limits/levy-khintchine-uniqueness-and-multivariate.md): uniqueness of the generating triplet on $\mathbb R^d$.

## Sources

- R. L. Schilling, *An Introduction to Lévy and Feller Processes*, arXiv:1603.00251v2 (2016), Definition 6.10 (p. 42), Eq. (7.1) (p. 44), and Remark 7.7 (p. 48). The remark gives uniqueness with the open unit-ball truncation. In dimension one, passing from the closed to the open truncation replaces the drift $\gamma$ by $\gamma - \int_{|x| = 1} x\,d\nu(x)$, leaving the Gaussian variance and the Lévy measure unchanged.
- The closed-truncation version on the real line is proved directly by `levyKhintchin_triple_unique`.

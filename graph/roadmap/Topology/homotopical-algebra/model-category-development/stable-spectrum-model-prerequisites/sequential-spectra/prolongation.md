# Untwisted prolongation of the coordinate

Fix a Quillen endoadjunction $G\dashv U$ on a model category $C$, with unit $\eta$ and counit $\varepsilon$. The prolonged adjunction $\widehat G\dashv\widehat U$ on sequential $G$-spectra applies $G$ and $U$, respectively, level by level to objects and morphisms. For a spectrum $X$ with bonds $\sigma_n:G X_n\to X_{n+1}$, the bond of $\widehat G X$ is $G(\sigma_n)$, with no interchange of the two copies of $G$. The bond of $\widehat U X$ is

$$
G U X_n \xrightarrow{\varepsilon_{X_n}} X_n
\xrightarrow{\eta_{X_n}} U G X_n \xrightarrow{U(\sigma_n)} U X_{n+1}.
$$

## Depends on

- [Sequential spectra for a Quillen endofunctor](spectra.md)
- [Adjunction between functors](../../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Natural transformation](../../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, Lemma 1.5, Corollary 1.6 and Remark 1.7, p. 6.

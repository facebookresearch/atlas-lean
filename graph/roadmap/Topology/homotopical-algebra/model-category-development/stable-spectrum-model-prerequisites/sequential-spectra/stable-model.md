# Stable model structure on sequential spectra

Let $C$ be a left proper cellular model category with generating cofibrations $I$ and a Quillen endoadjunction $G\dashv U$. The projective structure on $\mathrm{Sp}^{\mathbb N}(C,G)$ admits a left Bousfield localization at the sequential stabilization maps $S_G$ formed from $I$. This stable model category is left proper and cellular.

Its cofibrations are projective cofibrations. A map $X\to Y$ is a stable weak equivalence if and only if it induces a weak equivalence of simplicial sets

$$
\operatorname{map}(Y,Z)\longrightarrow\operatorname{map}(X,Z)
$$

for every $S_G$-local $Z$. Here $\operatorname{map}$ is the projective homotopy function complex; locality means projective fibrancy and the same mapping test for each member of $S_G$. Fibrations are defined by right lifting against the stable trivial cofibrations. The identity from the projective to the stable model is left Quillen.

## Depends on

- [Projective model structure on sequential spectra](projective-model.md)
- [Sequential stabilization maps](stabilization-maps.md)
- [Left Bousfield localization](../../left-bousfield-localization.md)
- [Simplicial set](../../../../simplicial-homotopy-theory/simplicial-set.md)
- [Quillen adjunctions](../../../quillen-adjunctions-and-quillen-functors/is-quillen-adjunction.md)

## Proof depends on

- [Cellularity of the sequential projective model](projective-cellularity.md)
- [Identity Quillen adjunction from equal cofibrations and inclusion of weak equivalences](../../../identity-comparisons-between-two-explicit-model/identity-adjunction-is-quillen.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, Definition 2.1 and Theorem 2.2, p. 10; §3, pp. 11–13, especially Definition 3.3; Theorem A.9, pp. 44–45.
- Emily Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf), Cambridge University Press, 2014, Definitions 11.2.1 and 11.3.1, pp. 137–138 (lifting convention), and Digression 12.3.3, p. 156 (identity functor).

# Stable model structure on symmetric spectra

Suppose $V$ is a left proper cellular symmetric monoidal model category, $C$ is a left proper cellular $V$-model category with generating cofibrations $I$, and $T$ is cofibrant in $V$. The projective structure on $\mathrm{Sp}^\Sigma(C,T)$ admits a left Bousfield localization at the symmetric stabilization maps $S_T$ formed from $I$. The resulting stable model is left proper and cellular.

The cofibrations are the projective cofibrations. A map $X\to Y$ is a stable equivalence exactly when

$$
\operatorname{map}(Y,Z)\longrightarrow\operatorname{map}(X,Z)
$$

is a weak equivalence of simplicial sets for each $S_T$-local object $Z$. Here $\operatorname{map}$ denotes the projective homotopy function complex. An object is $S_T$-local if and only if it is projectively fibrant and satisfies this mapping test for every member of $S_T$. Stable fibrations are the maps with the right lifting property against the stable trivial cofibrations. The identity functor from the projective model to the stable model is left Quillen.

## Depends on

- [Projective model structure on symmetric spectra](projective-model.md)
- [Symmetric stabilization maps](stabilization-maps.md)
- [Left Bousfield localization](../../left-bousfield-localization.md)
- [Simplicial set](../../../../simplicial-homotopy-theory/simplicial-set.md)
- [Quillen adjunctions](../../../quillen-adjunctions-and-quillen-functors/is-quillen-adjunction.md)

## Proof depends on

- [Identity Quillen adjunction from equal cofibrations and inclusion of weak equivalences](../../../identity-comparisons-between-two-explicit-model/identity-adjunction-is-quillen.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, Definition 2.1 and Theorem 2.2, p. 10; §7, standing hypotheses on p. 30, Theorem 7.2, p. 31 and Definition 7.7, p. 32.
- Emily Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf), Cambridge University Press, 2014, Definitions 11.2.1 and 11.3.1, pp. 137–138 (lifting convention), and Digression 12.3.3, p. 156 (identity functor).

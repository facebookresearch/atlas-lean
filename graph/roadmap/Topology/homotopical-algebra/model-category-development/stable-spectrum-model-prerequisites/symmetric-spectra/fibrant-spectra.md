# Fibrant symmetric spectra

Let $V$ be a left proper cellular symmetric monoidal model category and $C$ a left proper cellular $V$-model category. Fix a cofibrant object $T$ in $V$. A symmetric $T$-spectrum $X$ is stably fibrant (local for the symmetric stabilization maps) if and only if it is an $\Omega$-spectrum: for each integer $n\ge 0$, the object $X_n$ is fibrant in $C$ and the map

$$
X_n\longrightarrow (X_{n+1})^T
$$

adjoint to the bond $X_n\otimes T\to X_{n+1}$ is a weak equivalence in $C$. The exponent denotes the cotensor by $T$.

## Depends on

- [Stable model structure on symmetric spectra](stable-model.md)
- [Symmetric spectra as sphere modules](sphere-modules.md)
- [Adjunction between functors](../../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Symmetric stabilization maps](stabilization-maps.md)
- [Left Bousfield localization](../../left-bousfield-localization.md)

## Proof depends on

- [The symmetric free adjunction is Quillen](projective-free-adjunction.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, Theorem 2.2, p. 10; Proposition 3.2, p. 12; §7, standing hypotheses on p. 30, Definitions 7.6–7.7 and Theorem 7.8, p. 32.

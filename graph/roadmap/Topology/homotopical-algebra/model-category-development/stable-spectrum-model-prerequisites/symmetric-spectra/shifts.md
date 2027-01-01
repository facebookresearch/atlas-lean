# Shift adjunction on symmetric spectra

Let $V$ be a left proper cellular symmetric monoidal model category with tensor unit $\mathbf 1$, let $C$ be a left proper cellular $V$-model category and let $T$ be cofibrant in $V$. On symmetric $T$-spectra in $C$, the shifts $t\dashv s$ are the tensor and cotensor by the free symmetric spectrum $F_1\mathbf 1$ in $V$:

$$
tX=X\otimes_{S(T)}F_1\mathbf 1,\qquad
sX=\operatorname{Hom}_{S(T)}(F_1\mathbf 1,X).
$$

The right shift has $(sX)_n=X_{n+1}$ with action restricted along the inclusion $\Sigma_n\hookrightarrow\Sigma_{n+1}$ and with the shifted bonds. In each degree $n\ge 1$, the left shift has $(tX)_n=\Sigma_n\times_{\Sigma_{n-1}} X_{n-1}$, the induced object for the corresponding subgroup inclusion.

## Depends on

- [Cellular generating families](../cellular-generators.md)
- [Symmetric spectra as sphere modules](sphere-modules.md)
- [Free symmetric spectra and evaluation](free-evaluation.md)
- [The commutative sphere monoid of a coordinate](sphere-monoid.md)
- [Adjunction between functors](../../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, §6, pp. 29–30; §7, standing hypotheses on p. 30 and Definition 7.9, p. 32.

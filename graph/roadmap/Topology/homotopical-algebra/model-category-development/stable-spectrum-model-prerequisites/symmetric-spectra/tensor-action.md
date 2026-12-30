# The tensor action on symmetric spectra

Let $V$ be a symmetric monoidal model category, $C$ a $V$-model category and $T$ an object of $V$. For $X$ in $\mathrm{Sp}^\Sigma(C,T)$ and $L$ in $V$, tensoring $X$ by $L$ is the balanced product $X\otimes_{S(T)}F_0 L$, where $F_0 L$ is formed in $\mathrm{Sp}^\Sigma(V,T)$. Its level $n$ is $X_n\otimes L$. Its bond for $n\ge 0$ uses the symmetry $\tau$ of $V$ and the bond $\sigma_n$ of $X$:

$$
X_n\otimes L\otimes T\xrightarrow{1\otimes\tau_{L,T}}
X_n\otimes T\otimes L\xrightarrow{\sigma_n\otimes 1} X_{n+1}\otimes L.
$$

The right adjoint is cotensor by $L$, with levels $(X_n)^L$ and the corresponding twist in the bonds.

## Depends on

- [Symmetric spectra as sphere modules](sphere-modules.md)
- [Free symmetric spectra and evaluation](free-evaluation.md)
- [The commutative sphere monoid of a coordinate](sphere-monoid.md)
- [Adjunction between functors](../../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, §6, end of Definition 6.2 and discussion following Definition 6.3, pp. 29–30.

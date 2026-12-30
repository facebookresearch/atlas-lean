# Free symmetric spectra and evaluation

Let $V$ be a symmetric monoidal model category, $C$ a $V$-model category and $T$ an object of $V$. For each integer $n\ge 0$, evaluation on symmetric $T$-spectra sends $X$ to $X_n$ in $C$, forgetting the action. Its left adjoint is the functor

$$
F_n:C\longrightarrow\mathrm{Sp}^\Sigma(C,T),\qquad
A\longmapsto \widetilde F_n A\star S(T).
$$

Here $\widetilde F_n A$ is initial outside degree $n$; in degree $n$ it is the coproduct of copies of $A$ indexed by $\Sigma_n$ with the free permutation action. The product $\star$ is convolution with the sphere sequence. In particular $F_0 A$ has terms $A\otimes T^{\otimes m}$ for $m\ge 0$, with $A$ in degree zero.

## Depends on

- [Symmetric spectra as sphere modules](sphere-modules.md)
- [The commutative sphere monoid of a coordinate](sphere-monoid.md)
- [Convolution of symmetric sequences](convolution.md)
- [Adjunction between functors](../../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, Definition 6.3 and following paragraph, p. 30; description of the free group action after Definition 7.4, p. 31.

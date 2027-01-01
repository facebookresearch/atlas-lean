# Symmetric spectra as sphere modules

Let $V$ be a symmetric monoidal model category, $C$ a $V$-model category and $T$ an object of $V$. Here $C$ has enrichment, tensors and cotensors over $V$ compatible with its model structure. A symmetric $T$-spectrum is a right $S(T)$-module in symmetric sequences in $C$, for the convolution action by symmetric sequences in $V$. Write $\mathrm{Sp}^\Sigma(C,T)$ for their category.

In levels, the data are objects $X_n$ with $\Sigma_n$-actions and equivariant bonds $\sigma^X_n:X_n\otimes T\to X_{n+1}$ for $n\ge 0$. For every $n,p\ge 0$ the iterated bond

$$
X_n\otimes T^{\otimes p}\longrightarrow X_{n+p}
$$

must be $\Sigma_n\times\Sigma_p$-equivariant, with the two groups acting on their respective factors and by block permutations on the target. A morphism $X\to Y$ is a family of $\Sigma_n$-equivariant maps $f_n:X_n\to Y_n$ with $f_{n+1}\circ\sigma^X_n=\sigma^Y_n\circ(f_n\otimes 1_T)$ for every $n$.

## Depends on

- [Closed symmetric monoidal model categories](../../../closed-symmetric-monoidal-model-source-axioms/is-closed-symmetric-monoidal-model-categ.md)
- [Enriched categories and functor mapping objects](../../../../../CategoryTheory/enriched-categories/development-route/enriched-functor-mapping.md)
- [The commutative sphere monoid of a coordinate](sphere-monoid.md)
- [Convolution of symmetric sequences](convolution.md)
- [Symmetric sequences in a category](sequences.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, introduction, p. 2; Definition 5.6 and following paragraph, p. 26; Definition 6.2 and the right-module convention, pp. 29–30.

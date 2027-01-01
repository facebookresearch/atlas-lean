# Extension of a left ideal given by generators

Let $R$ and $S$ be semirings with identity, not necessarily commutative, and let $f:R\to S$ preserve zero, one, addition and multiplication. For $U\subseteq R$, write $\langle U\rangle_R$ for the smallest left ideal containing $U$. Write $f[U]=\{f(u):u\in U\}$. The extension of a left ideal $I$ is $f_*I=\langle f[I]\rangle_S$.

For any subset $U$ of $R$, including the empty set,

$$
f_*(\langle U\rangle_R)=\langle f[U]\rangle_S.
$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.map_span](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L185 "Ideal.map_span").

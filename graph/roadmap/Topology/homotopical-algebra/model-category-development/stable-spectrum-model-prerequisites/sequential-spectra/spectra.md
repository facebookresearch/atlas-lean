# Sequential spectra for a Quillen endofunctor

Let $G\dashv U$ be a Quillen adjunction from a model category $C$ to itself, with $G$ on the left. An object $X$ of $\mathrm{Sp}^{\mathbb N}(C,G)$ consists of objects $X_n$ of $C$ and bonding maps $\sigma^X_n:G X_n\to X_{n+1}$ for every integer $n\ge 0$.

A morphism $X\to Y$ consists of the family $f_n:X_n\to Y_n$ subject to the equations

$$
f_{n+1}\circ\sigma^X_n=\sigma^Y_n\circ G(f_n)\qquad(n\ge 0).
$$

## Depends on

- [Quillen adjunctions](../../../quillen-adjunctions-and-quillen-functors/is-quillen-adjunction.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, §1, Definition 1.1, p. 5.

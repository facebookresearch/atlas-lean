# A computable modulus for a bit-computable parametrization

Let $f:[0,1]\to\mathbb R^n$ be computable in the bit model. Then there is a total computable function $m:\mathbb N\to\mathbb N$ such that for every $r\in\mathbb N$ and all $s,t\in[0,1]$,

$$
|s-t|\le 2^{-m(r)}\quad\Longrightarrow\quad \lVert f(s)-f(t)\rVert\le 2^{-r}.
$$

The input precision $m(r)$ is independent of the parameter value. The proof of Theorem 4.11 uses this modulus on $[0,1]$ without assuming it as an extra hypothesis. In the proof of Theorem 3.2(4), the authors use a computable modulus on the parameter interval $[a,b]$ of a computable plane-valued function.

## Depends on

- [Computable parametrizations in the bit model](bit-computable-parametrizations.md)

## Proof depends on

None.

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [§3, definition of a modulus and proof of Theorem 3.2(4); §4, Construction 4.1 and the opening of the proof of Theorem 4.11](https://arxiv.org/abs/0802.4312v2).
- M. Braverman and M. Yampolsky, [“Computability of Julia sets”](https://doi.org/10.17323/1609-4514-2008-8-2-185-231), *Moscow Mathematical Journal* **8** (2008), 185–231, [“Oracle computation, computable real functions,” remark on the global modulus for a real-valued function on the unit interval](https://arxiv.org/abs/math/0610340v2).

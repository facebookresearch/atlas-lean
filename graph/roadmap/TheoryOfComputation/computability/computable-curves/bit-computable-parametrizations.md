# Computable parametrizations in the bit model

An oracle for a real $t$ is any function $O_t:\mathbb N\to\mathbb Q$ satisfying $|O_t(s)-t|\le 2^{-s}$ for every $s$. A map $f:[a,b]\to\mathbb R^n$ is *computable* if a single oracle Turing machine, given any $t\in[a,b]$ through any oracle for $t$ and any precision $r\in\mathbb N$ as input, outputs a rational point within Euclidean distance $2^{-r}$ of $f(t)$.

The map is *polynomial-time computable* if such a machine runs in time polynomial in $r+\ell$, where $\ell$ is the maximum length of the answers the oracle gives to its queries. A computable curve is the range of a continuous computable parametrization on an interval with rational endpoints $a<b$. In the polynomial-time case it admits a polynomial-time computable parametrization. The parametrization in these definitions need not be one-to-one.

## Depends on

None.

## Proof depends on

None.

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [§2, definitions of computability for functions and curves](https://arxiv.org/abs/0802.4312v2).

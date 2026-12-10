# Bound for the upper-numbering integral of a totally ramified Z_p-extension through its jumps

Let $K$ be a $p$-adic field in the sense of Brinon and Conrad, a field of characteristic $0$ complete with respect to a fixed discrete valuation whose residue field is perfect of characteristic $p > 0$, $\bar K$ an algebraic closure of $K$, $K_\infty \subset \bar K$ a totally ramified $\mathbb{Z}_p$-extension of $K$ with $\Gamma = \operatorname{Gal}(K_\infty/K)$, and $y_{-1} \le y_0 \le y_1 \le \cdots$ the [jumps of the upper ramification filtration](../../jumps-of-a-totally-ramified-z-p-extension.md) of $\Gamma$. For $n \ge 0$ let $K_n$ be the fixed field of $p^n\Gamma$, and let $\# \operatorname{Gal}(K_n/K)^y$ be the order of the ramification group of $K_n/K$ in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md). Let $h \ge 0$ be a real number and $N \ge 0$ an integer with $y_N > h$. Then for every $n \ge 0$

$$\int_{-1}^{h} \frac{dy}{\# \operatorname{Gal}(K_n/K)^y} \le p^{-n} \sum_{m=0}^{N} (y_m - y_{m-1})\, p^m.$$

## Depends on

- [Jumps of the upper ramification filtration of a totally ramified Z_p-extension](../../jumps-of-a-totally-ramified-z-p-extension.md), for the jumps $y_m$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $\operatorname{Gal}(K_n/K)^y$

## Proof depends on

- [Ramification of totally ramified Z_p-extensions](../../ramification-of-totally-ramified-z-p-extensions.md), for its clause 2, (1.68), which is Brinon–Conrad's (13.1.1): $\# \operatorname{Gal}(K_n/K)^y = p^{n-m}$ for $y_{m-1} < y \le y_m$ with $0 \le m \le n$, and $1$ otherwise

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Example 13.1.5, p. 200 (the jumps $y_m$); proof of
  Proposition 13.1.9, p. 204, (13.1.1) ("Compatibility of the upper numbering with quotients gives
  $\# \mathrm{Gal}(K_n/K)^y = \Gamma^y/(\Gamma^y \cap p^n\Gamma)$, so $\# \mathrm{Gal}(K_n/K)^y = p^{n-m}$ if
  $y_{m-1} < y \leqslant y_m$ with $0 \leqslant m \leqslant n$, $1$ otherwise"); proof of Lemma 13.1.10, p. 205 ("The
  integrand was computed in (13.1.1), with an especially nice formula when $y \leqslant y_n$, so by choosing $n_0$ large
  enough so that $y_{n_0} > h$ (as we may certainly do) we can replace the final integral over $[-1, h]$ with the
  analogous integral over $[-1, y_{n_0}]$ and use (13.1.1) to get $v(\mathfrak{D}_{L_n/K_n}) \leqslant \frac{1}{e}
  \sum_{m=0}^{n_0} (y_m - y_{m-1}) p^{m-n} = \frac{p^{-n}}{e} \sum_{m=0}^{n_0} (y_m - y_{m-1}) p^m$").

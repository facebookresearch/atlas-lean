# Uniform random-perturbation positivity principle

A generic Gaussian perturbation can make negative overlaps rare for every probability measure on every finite-dimensional unit sphere, with a perturbation strength independent of the dimension and the measure.

Use the Gaussian tilt $\nu_{g_v}$ of a probability measure $\nu$ on $S^{N-1}$ defined in [Uniform approximate Ghirlanda–Guerra identities for Gaussian sphere tilts](uniform-approximate-ghirlanda-guerra-identities-for-sphere-tilts.md).

**Theorem (Talagrand's positivity principle; Panchenko, 2007, Theorem 1).** For every $\varepsilon>0$, there is a sufficiently large $v\ge1$, depending only on $\varepsilon$, such that for every $N\ge1$ and every probability measure $\nu$ on $S^{N-1}$,

$$
\mathbb E_x\mathbb E_g\,\nu_{g_v}^{\otimes2}
\bigl\{(z^1,z^2):z^1\!\cdot z^2\le-\varepsilon\bigr\}
\le\varepsilon.
$$

## Depends on

- [Uniform approximate Ghirlanda–Guerra identities for Gaussian sphere tilts](uniform-approximate-ghirlanda-guerra-identities-for-sphere-tilts.md): approximate replica-overlap identities uniform in $N$ and $\nu$
- [Negative-overlap star bound for product measures on a Hilbert ball](negative-overlap-star-bound-for-hilbert-ball-measures.md): universal upper bound on simultaneous negative overlaps

## Proof

Let $a=\mathbb E_g\nu_{g_v}^{\otimes2}\{z^1\cdot z^2\le-\varepsilon\}$. Applying the approximate identities to the indicator that $z^1\cdot z^\ell\le-\varepsilon$ for $2\le\ell\le n$ gives, up to an error vanishing with $v$,

$$
\mathbb E_g\nu_{g_v}^{\otimes n}(A_{n,\varepsilon})
=a\prod_{\ell=2}^{n-1}\frac{\ell-1+a}{\ell}+o_v(1).
$$

The product-measure bound makes the left-hand side $O_\varepsilon((\log n)/n)$ uniformly in the tilted measure. First sending $v\to\infty$ and then $n\to\infty$ forces $\mathbb E_x a\to0$, which yields the stated choice of $v$.

## Sources

- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, Theorem 1 and proof, equations (2.6)–(2.8), [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).

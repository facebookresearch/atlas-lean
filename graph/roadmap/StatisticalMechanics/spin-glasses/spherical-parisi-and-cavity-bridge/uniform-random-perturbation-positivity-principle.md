# Uniform random-perturbation positivity principle

A generic Gaussian perturbation can make negative overlaps rare for every probability measure on every finite-dimensional unit sphere, with a perturbation strength independent of the dimension and the measure.

Use the Gaussian tilt $\nu_{g_v}$ of a probability measure $\nu$ on $S^{N-1}$ defined in [Generic Gaussian tilt of a sphere measure](generic-gaussian-tilt-of-sphere-measures.md).

**Theorem (Talagrand's positivity principle; Panchenko, 2007, Theorem 1).** For every $\varepsilon>0$, there is a sufficiently large $v\ge1$, depending only on $\varepsilon$, such that for every $N\ge1$ and every probability measure $\nu$ on $S^{N-1}$,

$$
\mathbb E_x\mathbb E_g\,\nu_{g_v}^{\otimes2}
\bigl\{(z^1,z^2):z^1\!\cdot z^2\le-\varepsilon\bigr\}
\le\varepsilon.
$$

## Depends on

- [Generic Gaussian tilt of a sphere measure](generic-gaussian-tilt-of-sphere-measures.md): the random perturbation and tilted replica measure

## Proof depends on

- [Uniform approximate Ghirlanda–Guerra identities for Gaussian sphere tilts](uniform-approximate-ghirlanda-guerra-identities-for-sphere-tilts.md): approximate replica-overlap identities with an error vanishing in $L^1(dx)$
- [Negative-overlap star bound for product measures on a Hilbert ball](negative-overlap-star-bound-for-hilbert-ball-measures.md): universal upper bound on simultaneous negative overlaps

## Proof

For fixed $x=(x_p)_{p\ge1}$, let

$$
a(x)=\mathbb E_g\nu_{g_v}^{\otimes2}\{z^1\cdot z^2\le-\varepsilon\}.
$$

Approximate the indicator of $(-\infty,-\varepsilon]$ by continuous functions before applying the approximate identities. The source obtains errors $\delta_{n,v}(x)$ satisfying $\mathbb E_x|\delta_{n,v}(x)|\to0$ as $v\to\infty$, for each fixed $n$, and

$$
\mathbb E_g\nu_{g_v}^{\otimes n}(A_{n,\varepsilon})
=a(x)\prod_{\ell=2}^{n-1}\frac{\ell-1+a(x)}{\ell}+\delta_{n,v}(x).
$$

The product-measure bound makes the left-hand side $O_\varepsilon((\log n)/n)$ uniformly in the tilted measure. Integrating over $x$, then sending $v\to\infty$ for fixed $n$, $n\to\infty$, and finally the source's truncation threshold $a_0\to0$, gives $\mathbb E_x a(x)\to0$ and hence the stated choice of $v$.

## Sources

- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, Theorem 1 and proof, equations (9)–(11), [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).

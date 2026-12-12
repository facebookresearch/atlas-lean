# Besov dual pairing on the torus

For $d\ge1$ use inhomogeneous [dyadic Besov norms](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md) on the unit torus $\mathbb T^d$. Write $B^s_{p,q}$ for the completion of smooth functions under that norm, including when an integrability index is $\infty$. Let $1\le p,q\le\infty$, $p',q'$ be the conjugate indices, defined by $1/p+1/p'=1$ and $1/q+1/q'=1$ with $1/\infty=0$, and $0\le s<1$. Use Lebesgue measure $dz$ of total mass one on the period square for integration and the spatial $L^p$ norms. The pairing $(f,g)\mapsto\int_{\mathbb T^d}f(z)g(z)\,dz$ of smooth real-valued functions extends uniquely to a continuous bilinear pairing on $B^s_{p,q}\times B^{-s}_{p',q'}$, with

$$
|\langle f,g\rangle|\le C\|f\|_{B^s_{p,q}}\|g\|_{B^{-s}_{p',q'}}.
$$

In particular, a negative-Hölder coefficient in $B^{-s}_{\infty,\infty}$ may be paired with an element of $B^s_{1,1}$ in this smooth-completion convention.

## Depends on

- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md) (norm; take the smooth completion)

## Proof depends on

- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md)

## Expansion

Record the bounded-overlap identity of paired dyadic blocks and the spatial and sequence Hölder estimates, separately from the density argument giving uniqueness of the extension.

## Sources

- P. Tsatsoulis and H. Weber, *Spectral gap for the stochastic quantization equation on the 2-dimensional torus*, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 1204–1249, [journal version](https://doi.org/10.1214/17-AIHP837), (1.5), p. 1207, Proposition A.8, p. 1242, and the $B^s_{1,1}$ pairing in (3.15), p. 1215.
- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, [journal version](https://doi.org/10.1214/16-AOP1116), §3.4, Proposition 7, pp. 2419–2420, and the periodic convention of §4.2.

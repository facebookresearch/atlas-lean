# Energy balance for a degree-minus-one potential

Let $H=H_0+V$ on $D(H_0)=H^2(\mathbb R^n)$, where $H_0=-\Delta$, $V$ is symmetric and relatively $H_0$-bounded, and $U(-s)VU(s)=e^{-s}V$ for all $s\in\mathbb R$. Every eigenfunction $\psi\in D(H)$ with $H\psi=\lambda\psi$ and $\|\psi\|_2=1$ satisfies

$$\lambda=-T_\psi=\frac12 V_\psi<0.$$

In particular, for the attractive hydrogen potential this holds for each normalized eigenfunction, not just for a ground state or a trial state.

## Depends on

- [Normalized spatial dilation](normalized-spatial-dilation.md)
- [Schrödinger sums with a degree-minus-one perturbation](schrodinger-sums-with-a-degree-minus-one-perturbation.md)

## Proof depends on


- [Finite dilation commutator on an eigenfunction](finite-dilation-commutator-on-an-eigenfunction.md)
- [Dilation of the free Laplacian on its Sobolev domain](free-scaling-on-the-sobolev-domain.md): use the free kinetic scaling; for $V$ use its assumed degree rather than any pointwise formula.
- [The unitary dilation group and its generator](the-unitary-dilation-group-and-its-generator.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Plancherel inner-product identity on $L^2$](../../../Analysis/harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): compute the kinetic expectation in Fourier variables using the free multiplier (7.32), with the multiplier scaled to the chosen Fourier convention.
- [Strong limit of the dilation difference quotient](strong-dilation-difference-quotient.md)

## Expansion

Attach the free Fourier multiplier from §7.3, p. 198, (7.32), scaled to the chosen Fourier convention. Use it with Plancherel to establish $T_\psi=\langle\psi,H_0\psi\rangle>0$ for every nonzero $\psi\in H^2(\mathbb R^n)$: the multiplier is positive off the Lebesgue-null set $\{0\}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=271), AMS Graduate Studies in Mathematics 157, §10.2, Theorem 10.4, p. 259, (10.11)–(10.13); §7.3, p. 198, the free Fourier multiplier (7.32).


## Related topics

- [Uncertainty estimate of the hydrogen ground state](../uncertainty-estimate-of-the-hydrogen-ground-state.md): the linked page minimizes a trial energy as a function of radius, rather than giving the exact identity for eigenstates.

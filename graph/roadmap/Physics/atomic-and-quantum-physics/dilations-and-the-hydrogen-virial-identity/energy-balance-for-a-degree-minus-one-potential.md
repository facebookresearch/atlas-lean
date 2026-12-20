# Energy balance for a degree-minus-one potential

Let $H=H_0+V$ on $D(H_0)=H^2(\mathbb R^n)$, where $H_0=-\Delta$, $V$ is symmetric and relatively $H_0$-bounded, and $U(-s)VU(s)=e^{-s}V$ for all $s\in\mathbb R$. Every eigenfunction $\psi\in D(H)$ with $H\psi=\lambda\psi$ and $\|\psi\|_2=1$ satisfies

$$\lambda=-T_\psi=\frac12 V_\psi<0.$$

In particular, for the attractive hydrogen potential this holds for each normalized eigenfunction, not just for a ground state or a trial state.

## Depends on

- [Normalized spatial dilation](normalized-spatial-dilation.md)
- [Schrödinger sums with a degree-minus-one perturbation](schrodinger-sums-with-a-degree-minus-one-perturbation.md)

## Proof depends on

- [Finite dilation commutator on an eigenfunction](finite-dilation-commutator-on-an-eigenfunction.md)
- [Two scaling weights of the Coulomb Hamiltonian](two-scaling-weights-of-the-coulomb-hamiltonian.md): use the free kinetic scaling; for $V$ use its assumed degree rather than any pointwise formula.
- [The unitary dilation group and its generator](the-unitary-dilation-group-and-its-generator.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Plancherel inner-product identity on $L^2$](../../../Analysis/harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): compute the kinetic expectation in Fourier variables using the free multiplier (7.32), with the multiplier scaled to the chosen Fourier convention.

## Expansion

Attach the strong limit of $(H-H(s))/s$ on the free domain: (10.10) gives $2H_0+V$, with the opposite sign to the last expectation printed in (10.12), p. 259. Its expectation vanishes either way. For the strict positivity of $T_\psi$ for a nonzero vector use the free Fourier multiplier (7.32), p. 198.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=271), AMS Graduate Studies in Mathematics 157, §10.2, Theorem 10.4, p. 259, (10.11)–(10.13); §7.3, p. 198, the free Fourier multiplier (7.32).


## Related topics

- [Uncertainty estimate of the hydrogen ground state](../uncertainty-estimate-of-the-hydrogen-ground-state.md): the linked page minimizes a trial energy as a function of radius, rather than giving the exact identity for eigenstates.

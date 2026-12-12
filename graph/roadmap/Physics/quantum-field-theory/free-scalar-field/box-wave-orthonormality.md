# Fourier waves are orthonormal in a periodic box

The box carries its physical volume measure, not probability measure. The normalization of each spatial wave compensates for that difference.

**Lemma.** Use the spatial conventions of the [periodic box](box-mode-data.md): $L>0$, $T_L^3=\mathbb R^3/(L\mathbb Z)^3$, and volume measure $d^3x$ with total mass $V=L^3$. For any two momenta $k,p\in(2\pi/L)\mathbb Z^3$, put $b_k(x)=V^{-1/2}e^{ik\cdot x}$ and likewise for $b_p$. Then

$$
\int_{T_L^3}\overline{b_k(x)}\,b_p(x)\,d^3x=\delta_{kp},\qquad
\int_{T_L^3}e^{i(p-k)\cdot x}\,d^3x=V\delta_{kp}.
$$

Here $\delta_{kp}$ is one for $k=p$ and zero otherwise. The second formula is the first with the normalization factors removed. Both include zero momentum, and neither requires that the modes belong to a particular cutoff.

## Proof

Write $k=2\pi j/L$ and $p=2\pi h/L$ with $j,h\in\mathbb Z^3$. In unit coordinates $\theta=x/L$, $d^3x=V\,d\theta$ for product Haar probability measure $d\theta$. The two factors $V^{-1/2}$ cancel $V$ and the integral becomes the inner product of the [unit-torus monomials](fourier-monomial-orthonormality.md) indexed by $j,h$. This is $\delta_{jh}=\delta_{kp}$. In particular the unnormalized diagonal integral is the volume of the box, not one.

## Depends on

- [Periodic box data for a massive scalar mode](box-mode-data.md)

## Proof depends on

- [Periodic box data for a massive scalar mode](box-mode-data.md)
- [Fourier monomials are orthonormal on the unit torus](fourier-monomial-orthonormality.md)

## Sources

- Michael Dine, [*Free Scalar Fields*, §1, the box integral between Eqs. (6) and (7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), gives the Kronecker factors with volume $V$; Eq. (3) uses the spatial normalization $1/\sqrt V$.

# Local equation and nearest-neighbor values of the domino Fourier kernel

Let $P$ be the [domino Fourier kernel with weights $1$ and $i$](kenyon-domino-fourier-kernel.md) on $\mathbb Z^2$. For every $(x,y)\ne(0,0)$ it satisfies

$$
P(x+1,y)+P(x-1,y)+i P(x,y+1)+i P(x,y-1)=0.
$$

The kernel vanishes whenever $x+y$ is even, including at the origin. Its values one step east and north of the origin are

$$
P(1,0)=\frac14,\qquad P(0,1)=-\frac{i}{4}.
$$

## Depends on

- [Domino Fourier kernel with weights 1 and i](kenyon-domino-fourier-kernel.md)

## Proof depends on

- [Fourier coefficients of a Fourier monomial on the 2-torus](../../../Analysis/harmonic-analysis/fourier-series/brezis-gallou-t-inequality-on-the-two-dimensiona/fourier-coefficients-and-the-lowest-shell-witnes/m-fourier-coeff-monomial.md)
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- R. Kenyon, [*Local statistics of lattice dimers*](https://www.numdam.org/item/AIHPB_1997__33_5_591_0/), Ann. Inst. H. Poincaré Probab. Statist. 33 (1997), 591–618, §5, Theorem 16, p. 615; p. 616, text above Fig. 5 (parity), Fig. 5 (neighbor values) and last paragraph (the equation away from the origin).

# Fourier formula for the whole-plane domino coupling function

Use the [signed square-lattice Kasteleyn weights](kenyon-square-grid-kasteleyn-laplacian.md) at unit mesh. Let $C_0$ be the whole-plane coupling function on $\mathbb Z^2$ (the limit of inverse entries for squares of side $2n$ centered at the origin). For the white source $0$ and a black site $w=x+iy$,

$$C_0(0,w)=\frac{1}{4\pi^2}\int_0^{2\pi}\int_0^{2\pi}\frac{e^{i(x\theta-y\phi)}}{2i\sin\theta+2\sin\phi}\,d\theta\,d\phi.$$

For another white source $v$ and a black target $w$, the entry is $C_0(v,w)=C_0(0,w-v)$, using the displacement in lattice units.

## Depends on

- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)

## Proof depends on

- [Kasteleyn's Pfaffian and determinant theorem for planar dimer models](kasteleyn-pfaffian-and-determinant-theorem.md)
- [Domino Fourier kernel with weights 1 and i](kenyon-domino-fourier-kernel.md)
- [Local equation and nearest-neighbor values of the domino Fourier kernel](kenyon-domino-fourier-kernel-equation.md)
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)

## Expansion

Transfer the Fourier inversion to signed weights and state the inverse-entry limit along the squares of §5.1.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.1, Proposition 10 and Fig. 6, p. 12. The formula uses the signed gauge of §3.3, not the unsigned horizontal/vertical gauge of Kenyon's earlier paper.
- R. Kenyon, [*Local statistics of lattice dimers*](https://www.numdam.org/item/AIHPB_1997__33_5_591_0/), Ann. Inst. H. Poincaré Probab. Statist. 33 (1997), 591–618, §5, Theorem 16, p. 615, and Fig. 5 and the final paragraph on p. 616, for the kernel and local equation with weights $1,i$ only.

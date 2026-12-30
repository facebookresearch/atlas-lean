# Domino Fourier kernel with weights 1 and i

Give every horizontal edge of the unit square lattice weight $1$ and every vertical edge weight $i$, where $i^2=-1$. The weights are the same in opposite directions. The weighted adjacency operator on functions $f:\mathbb Z^2\to\mathbb C$ is

$$
(Af)(x,y)=f(x+1,y)+f(x-1,y)+i f(x,y+1)+i f(x,y-1).
$$

For $(x,y)\in\mathbb Z^2$, define the domino Fourier kernel $P:\mathbb Z^2\to\mathbb C$ in this convention by

$$
P(x,y)=\frac{1}{4\pi^2}\int_0^{2\pi}\int_0^{2\pi}
\frac{e^{i(x\theta+y\phi)}}{2\cos\theta+2i\cos\phi}\,d\theta\,d\phi.
$$

The integral uses Lebesgue measure on the angle square, ignoring the points where both cosines vanish.

## Depends on

- [Kasteleyn orientation and Kasteleyn matrix of a planar graph](kasteleyn-orientation-and-matrix.md) (the square-grid edge weights)
- [Integration against a torus character](../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-on-a-product-of-circles/integration-against-a-torus-character.md)

## Proof depends on

None.

## Sources

- R. Kenyon, [*Local statistics of lattice dimers*](https://www.numdam.org/item/AIHPB_1997__33_5_591_0/), Ann. Inst. H. Poincaré Probab. Statist. 33 (1997), 591–618, §2.1, pp. 594–596, for the lattice and weighted adjacency matrix; §5, Theorem 16, p. 615, and the weight convention on p. 616, for the kernel.

# Large-distance asymptotics of the whole-plane domino coupling function

Use the [signed square-lattice Kasteleyn weights](kenyon-square-grid-kasteleyn-laplacian.md) at unit mesh. Let $C_0$ be the whole-plane coupling function on $\mathbb Z^2$ (the limit of inverse entries for squares of side $2n$ centered at the origin). For the white source at the origin and a black target $w$, the following estimates hold.

As $|w|\to\infty$ along the indicated sublattice,

$$C_0(0,w)=\begin{cases}
\pi^{-1}\operatorname{Re}(1/w)+O(|w|^{-2}),&w\in B_0,\\
i\pi^{-1}\operatorname{Im}(1/w)+O(|w|^{-2}),&w\in B_1.
\end{cases}$$

For another white source the infinite-volume entry uses the displacement from that source; thus the parity in the displayed formulas is the parity of the displacement.

## Depends on

- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)
- [Fourier formula for the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-function.md)

## Proof depends on


- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)
- [Horizontal potential-kernel difference for the real domino coupling function](kenyon-plane-real-coupling-dipole.md)
- [Vertical potential-kernel difference for the imaginary domino coupling function](kenyon-plane-imaginary-coupling-dipole.md)

## Expansion

The horizontal and vertical dipole identities give the spacing-two convention: divide each displacement from a source vertex by two before evaluating the unit-lattice Green profile. The remaining prerequisite is the logarithmic estimate for that profile, normalized by the positive graph Laplacian, as $|z|\to\infty$ on $\mathbb Z+i\mathbb Z$:

$$ g(z)=-\frac{1}{2\pi}\log|z|+c_0+O(|z|^{-2}). $$

Here $c_0$ is independent of $z$. The estimate also implies that the difference of any two fixed translates tends to zero. Kenyon states it in Lemma 12, equation (3), and cites Stöhr for its proof; the conversion must account for Stöhr’s Laplacian being $-1/4$ times Kenyon’s.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.1, Theorem 11 and its proof, and Lemma 12, pp. 12–13; Proposition 10 and the following paragraph, p. 12, for the infinite-volume and displacement conventions.

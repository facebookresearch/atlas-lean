# Fourier formula and large-distance behavior of the whole-plane domino coupling function

Use the [signed square-lattice Kasteleyn weights](kenyon-square-grid-kasteleyn-laplacian.md) at unit mesh. Let $C_0$ be the whole-plane coupling function on $\mathbb Z^2$ (the limit of inverse entries for squares of side $2n$ centered at the origin). For the white source $0$ and a black site $w=x+iy$,

$$C_0(0,w)=\frac{1}{4\pi^2}\int_0^{2\pi}\int_0^{2\pi}\frac{e^{i(x\theta-y\phi)}}{2i\sin\theta+2\sin\phi}\,d\theta\,d\phi.$$

As $|w|\to\infty$ along the indicated sublattice,

$$C_0(0,w)=\begin{cases}
\pi^{-1}\operatorname{Re}(1/w)+O(|w|^{-2}),&w\in B_0,\\
i\pi^{-1}\operatorname{Im}(1/w)+O(|w|^{-2}),&w\in B_1.
\end{cases}$$

For another white source the infinite-volume entry uses the displacement from that source; thus the parity in the displayed formulas is the parity of the displacement.

## Depends on

- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)

## Proof depends on

None.

## Expansion

State the Fourier inversion for the signed lattice operator, the whole-plane lattice Green function normalized up to a constant, and its logarithmic asymptotic with the remainder used for first differences.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.1, Proposition 10, Fig. 6, Theorem 11 and Lemma 12, pp. 12–13. The formulas use the signed gauge of §3.3, not the unsigned horizontal/vertical gauge of Kenyon's earlier paper.

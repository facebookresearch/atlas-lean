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
- [Fourier formula for the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-function.md)
- [Horizontal potential-kernel difference for the real domino coupling function](kenyon-plane-real-coupling-dipole.md)
- [Vertical potential-kernel difference for the imaginary domino coupling function](kenyon-plane-imaginary-coupling-dipole.md)
- [Logarithmic asymptotics of the square-lattice Green profile](square-lattice-green-profile-asymptotics.md)

In the items below $w$ always lies in $B_0(\mathbb Z^2)=1+2\mathbb Z[i]$, the class on which $\tfrac{w-1}{2}$ and $\tfrac{w+1}{2}$ are Gaussian integers, and $|w|\to\infty$ is taken within this class.

- Prove that $\operatorname{Re} C_0(0, \cdot)$ is the unique function on $B_0(\mathbb Z^2)=1+2\mathbb Z[i]$ with $\Delta \operatorname{Re} C_0 = \delta_1 - \delta_{-1}$ that tends to $0$ at infinity (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 11, p. 13).
- Prove that, for every $w\in1+2\mathbb Z[i]$, $\operatorname{Re} C_0(0, w) = G_0(0, \tfrac{w-1}{2}) - G_0(0, \tfrac{w+1}{2})$, with $G_0$ the Green's function of $B_0(\mathbb Z^2)$ in its own coordinates (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 11, p. 13).
- Prove that, as $|v|\to\infty$ in $\mathbb Z[i]$, $G_0(0, v) = -\frac{1}{2\pi} \log |v| + c_0 + O(|v|^{-2})$ for a constant $c_0$; the next item applies it at $v=\tfrac{w\mp1}{2}$ with $w\in1+2\mathbb Z[i]$ (used without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, Lemma 12, p. 13, citing A. Stöhr, 1954, Math. Nachr. 3).
- Prove that, as $|w|\to\infty$ in $1+2\mathbb Z[i]$, $\operatorname{Re} C_0(0, w) = \frac{1}{2\pi} \operatorname{Re} \log \frac{w+1}{w-1} + O(|w|^{-2})$ (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 11, p. 13).
- Prove that, as $|w|\to\infty$ in $1+2\mathbb Z[i]$, $\frac{1}{2\pi} \operatorname{Re} \log \frac{w+1}{w-1} = \operatorname{Re} \frac{1}{\pi w} + O(|w|^{-2})$ (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 11, p. 13).

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.1, Theorem 11 and its proof, and Lemma 12, pp. 12–13; Proposition 10 and the following paragraph, p. 12, for the infinite-volume and displacement conventions.
- arXiv:math-ph/9910002v1 (1999), read; published as R. Kenyon, *Annals of Probability* 28(2):759–795, 2000. The step locators follow this version.

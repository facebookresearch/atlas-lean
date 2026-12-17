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

## Expansion

State the whole-plane potential-kernel difference for $\operatorname{Re}C_0$ and its imaginary counterpart in the proof of Theorem 11. State the logarithmic potential-kernel estimate of Lemma 12, including its $O(|w|^{-2})$ remainder and the spacing-two lattice convention used for the first differences.

- Prove that $\operatorname{Re} C_0(0, \cdot)$ is the unique function on $B_0(\mathbb Z^2)$ with $\Delta \operatorname{Re} C_0 = \delta_1 - \delta_{-1}$ that tends to $0$ at infinity (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 11, p. 13).
- Prove that $\operatorname{Re} C_0(0, w) = G_0(0, \tfrac{w-1}{2}) - G_0(0, \tfrac{w+1}{2})$, with $G_0$ the Green's function of $B_0(\mathbb Z^2)$ in its own coordinates (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 11, p. 13).
- Prove that $G_0(0, v) = -\frac{1}{2\pi} \log |v| + c_0 + O(|v|^{-2})$ for a constant $c_0$ (used without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, Lemma 12, p. 13, citing H. Stöhr's paper listed there as ref. [16]).
- Prove that $\operatorname{Re} C_0(0, w) = \operatorname{Re} \frac{1}{\pi w} + O(|w|^{-2})$ for $w \in B_0$ (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 11, p. 13).
- Prove that $C_0(0, w) = i \operatorname{Im} \frac{1}{\pi w} + O(|w|^{-2})$ for $w \in B_1$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 11, p. 13).

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.1, Theorem 11 and its proof, and Lemma 12, pp. 12–13; Proposition 10 and the following paragraph, p. 12, for the infinite-volume and displacement conventions.
- arXiv:math-ph/9910002v1 (1999), read; published as R. Kenyon, *Annals of Probability* 28(2):759–795, 2000. The step locators follow this version.

# Vertical potential-kernel difference for the imaginary domino coupling function

Use the signed square-lattice weights at unit mesh, and let $C_0$ be the whole-plane coupling function with white source at $0$. Put $L=\mathbb Z+i\mathbb Z$ and $B_1=i+2L$. In unit coordinates on the spacing-two graph, the positive graph Laplacian is

$$ (\Delta_L g)(z)=4g(z)-g(z+1)-g(z-1)-g(z+i)-g(z-i). $$

Let $g:L\to\mathbb R$ be a Green profile satisfying $\Delta_L g=\delta_0$, where $\delta_0$ is $1$ at $0$ and $0$ elsewhere, and assume $g(z)-g(z-a)\to0$ as $|z|\to\infty$ for every $a\in L$. Then for every $w\in B_1$,

$$ \operatorname{Im}C_0(0,w)=g\!\left(\frac{w+i}{2}\right)-g\!\left(\frac{w-i}{2}\right). $$

The positive term is centered at $-i$ and the negative term at $i$. The difference does not depend on the additive constant in $g$.

## Depends on

- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)
- [Fourier formula for the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-function.md)

## Proof depends on

- [Discrete analyticity and boundary data of Kenyon’s coupling function](kenyon-discrete-coupling-boundary-data.md)

## Sources

- R. Kenyon, “Conformal invariance of domino tiling,” Ann. Probab. 28 (2000), 759–795, doi:10.1214/aop/1019160260; arXiv:math-ph/9910002v1, §5.1, imaginary case at the end of the proof of Theorem 11, p. 13, and §4.1, signed Laplacian equation in the proof of Lemma 9, p. 11.

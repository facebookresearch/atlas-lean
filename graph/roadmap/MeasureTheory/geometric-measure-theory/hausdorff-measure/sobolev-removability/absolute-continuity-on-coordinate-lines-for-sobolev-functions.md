# Absolute continuity on coordinate lines for Sobolev functions

**Theorem (Nikodym; Kinnunen, Theorem 2.36, forward direction).** Let $n\ge 2$, let $G\subseteq\mathbb R^n$ be open, and let $V$ be an open set whose closure is compact and contained in $G$. Suppose $1\le p\le\infty$ and $u\in W^{1,p}_{\mathrm{loc}}(G)$, so that $u$ and its weak first partial derivatives are locally in $L^p$. There is a single representative $u^*$ of $u$ on $V$ with the following property in every coordinate direction.

For $i\in\{1,\ldots,n\}$, write $\iota_i(z,t)$ for the point obtained by inserting $t\in\mathbb R$ in position $i$ of $z\in\mathbb R^{n-1}$. For Lebesgue-almost every $z$, the function $t\mapsto u^*(\iota_i(z,t))$ is absolutely continuous on every compact interval contained in the slice $V_{i,z}=\{t\in\mathbb R:\iota_i(z,t)\in V\}$. Its ordinary derivative equals $D_i u(\iota_i(z,t))$ for Lebesgue-almost every $t\in V_{i,z}$, where $D_i u$ is the weak partial derivative in direction $i$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Product integral as an iterated integral](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): after multiplying by a cutoff equal to one on $V$, choose smooth convolution approximations with common compact support and summable $W^{1,1}$ errors. Fubini gives summable $L^1$ errors for the directional derivatives on almost every parallel line.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the smooth slices vanish sufficiently far to the left, so each is the integral of its derivative from a common starting point there. The $L^1$ convergence of the derivatives on each good line gives uniform convergence of the slices and identifies their limit as an absolutely continuous primitive of the restricted weak partial.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §2.6, [Theorem 2.36, forward direction, p. 55](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58), [proof, pp. 56–58](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=59).

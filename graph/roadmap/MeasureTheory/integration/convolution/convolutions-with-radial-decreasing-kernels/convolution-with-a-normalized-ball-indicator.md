# Convolution with a normalized ball indicator

Write $B(x,r)$ for the open Euclidean ball and $|B(x,r)|$ for its Lebesgue volume. Let $f\in L^1(\mathbb R^n)$ be real-valued and put $K=\mathbf1_{B(0,1)}/|B(0,1)|$. For $t>0$ its dilation $K_t(y)=t^{-n}K(y/t)$ is $\mathbf1_{B(0,t)}(y)/|B(0,t)|$. For every $x\in\mathbb R^n$,

$$
(f*K_t)(x)=\int_{\mathbb R^n}f(y)K_t(x-y)\,dy
=\frac{1}{|B(x,t)|}\int_{B(x,t)} f(y)\,dy.
$$

The $L^1$ norm of $f*K_t$ is at most $\|f\|_1$ for every $t>0$, and $(f*K_t)(x)\to f(x)$ as $t\downarrow0$ for Lebesgue-almost every $x$. At every $x$ one has

$$
\sup_{t>0}|(f*K_t)(x)|\le Mf(x),\qquad
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy.
$$

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§3.2, Example 3.10, p. 64](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=67); [§3.1, Theorem 3.4, p. 60](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=63) and [§2.3, Theorem 2.24, p. 46](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=49).

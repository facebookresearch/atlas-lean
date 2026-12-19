# Uniform continuity of convolution at conjugate exponents

Let $n\ge1$. For $1\le p\le\infty$, let $p'$ satisfy $1/p+1/p'=1$, with $1/\infty=0$. Take real Lebesgue-measurable representatives $f\in L^p(\mathbb R^n)$ and $g\in L^{p'}(\mathbb R^n)$. At every $x\in\mathbb R^n$ the integral

$$
 F(x)=\int_{\mathbb R^n}f(x-y)g(y)\,dy
$$

converges absolutely. The resulting function is uniformly continuous on $\mathbb R^n$ and satisfies $\sup_x|F(x)|\le\|f\|_p\|g\|_{p'}$.

More precisely, if $p<\infty$ and $(\tau_h f)(y)=f(y+h)$, then for all $x,h\in\mathbb R^n$,

$$
 |F(x+h)-F(x)|\le \|\tau_h f-f\|_p\,\|g\|_{p'}.
$$

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§3.1, Theorem 3.7, p. 61](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=64) and [its translation estimate and proof, p. 62](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=65); [§1.7, Theorem 1.61, pp. 30–31](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=33). The increment estimate occurs in the proof of Theorem 3.7.

# Itô's formula for a function of the reflection-coupled distance

Let $d\ge 1$, let $U\in C^2(\mathbb R^d,\mathbb R)$ have globally Lipschitz gradient, and let $B$ be a $d$-dimensional Brownian motion. Let $(X,Y)$ be a solution, started at distinct points, of the coupled system $dX_t=-\nabla U(X_t)\,dt+\sqrt{2}\,dB_t$ and

$$
dY_t=-\nabla U(Y_t)\,dt+\sqrt{2}\,(I_d-2e_te_t^{\mathsf T})\,dB_t\quad(t<\tau),
\qquad Y_t=X_t\quad(t\ge\tau),
$$

where $r_t=\|X_t-Y_t\|_2$, $e_t=(X_t-Y_t)/r_t$ and $\tau$ is the first time with $r_t=0$. Put $W_t=\int_0^t\langle e_s,dB_s\rangle$.

Let $f\in C^1([0,\infty))$ be such that $f'$ is locally absolutely continuous on $(0,\infty)$, so that $f''$ exists almost everywhere and is locally integrable. Then, almost surely, for every $t<\tau$,

$$
f(r_t)=f(r_0)+2\sqrt{2}\int_0^t f'(r_s)\,dW_s
+\int_0^t\Bigl(4f''(r_s)-f'(r_s)\,\langle e_s,\nabla U(X_s)-\nabla U(Y_s)\rangle\Bigr)\,ds .
$$

## Depends on

- [Multidimensional Brownian motion](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md), for the equation of $r_t$.

## Expansion

- Add pages, each with its source, for the Itô–Tanaka formula and the occupation-times formula for continuous real semimartingales, which extend Itô's formula from $C^2$ functions to $C^1$ functions with locally absolutely continuous derivative; the derivation below uses both. Here the distance $r_t$ has quadratic variation $\langle r\rangle_t=8t$ before $\tau$. Add also a page for the existence of a solution of the coupled system, the reflection coupling (Eberle (2)–(3)).
- A good expansion also proves the case used here from those two formulas. Fix $k$ with $r_0\in(1/k,k)$ and stop at $T_k$; the stopped distance is a continuous semimartingale with values in $[1/k,k]$ and $\langle r\rangle_t=8(t\wedge T_k)$. Let $g\in C^1(\mathbb R)$ equal $f$ on $[1/k,k]$ and have constant derivative on $(-\infty,1/k]$ and on $[k,\infty)$. Then $g'$ is absolutely continuous and of bounded variation, with $g''=f''\mathbf 1_{[1/k,k]}\in L^1$, so $g''(dx)=g''(x)\,dx$, and $g'_-=f'$ on $[1/k,k]$. The Itô–Tanaka formula gives, for $t\le T_k$, $f(r_t)=f(r_0)+\int_0^t f'(r_s)\,dr_s+\frac12\int_{\mathbb R}L^x_t\,g''(x)\,dx$. The map $x\mapsto L^x_t$ is càdlàg and vanishes outside the range of $r$ on $[0,t]$, hence is bounded, so $\int L^x_t\,|g''(x)|\,dx<\infty$. The occupation-time formula for $\min((g'')^{\pm},n)$ and monotone convergence as $n\to\infty$ give $\int_{\mathbb R}L^x_t\,g''(x)\,dx=\int_0^t g''(r_s)\,d\langle r\rangle_s=8\int_0^t f''(r_s)\,ds$. Letting $k\to\infty$, since $T_k\uparrow\tau$, gives the formula above, with $dr_s=2\sqrt2\,dW_s-\langle e_s,\nabla U(X_s)-\nabla U(Y_s)\rangle\,ds$.

## Sources

- A. Eberle, *Reflection couplings and contraction rates for diffusions*, Probability Theory and Related Fields 166 (2016), 851–886, §4, the Itô equations (60), which the source states, without a proof or reference for the $C^1$ case, for every $f$ that is $C^1$ with absolutely continuous $f'$ (the locally absolutely continuous form used here follows by localizing at $T_k=\inf\{t:r_t\notin(1/k,k)\}$), [DOI:10.1007/s00440-015-0673-1](https://doi.org/10.1007/s00440-015-0673-1). The locators were checked against [arXiv:1305.1233v4](https://arxiv.org/abs/1305.1233v4). Here $\sigma=\sqrt{2}I_d$ and $G=I_d$, so $|\sigma^{-1}z|=\|z\|_2/\sqrt{2}$.
- S. Lototsky, *A Summary of Local Time for Semimartingales*, University of Southern California, [PDF](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/LocalTime-summary.pdf), p. 1, in its section "General Case". For a continuous real semimartingale $X$ with local time $L^x_t$ it states the local time as $L^x_t=\lim_{\varepsilon\downarrow0}\varepsilon^{-1}\int_0^t\mathbf 1\{x\le X_s<x+\varepsilon\}\,d\langle X\rangle_s$ (item (1) of the three definitions) with a modification that is càdlàg in $x$ (Basic facts, item (1)), the occupation-time formula $\int_0^t h(X_s)\,d\langle X\rangle_s=\int_{\mathbb R}h(x)\,L^x_t\,dx$ for bounded measurable $h$ (item (2)), and the Itô–Tanaka formula $f(X_t)=f(X_0)+\int_0^t f'_-(X_s)\,dX_s+\frac12\int_{\mathbb R}L^x_t\,f''(dx)$ for $f$ absolutely continuous with $f'$ of bounded variation (Basic facts, item (3)).

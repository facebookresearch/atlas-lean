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


- [Multidimensional Brownian motion](../../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Reflection coupling of Langevin diffusions](langevin-diffusion-reflection-coupling.md)

## Proof depends on


- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md), for the equation of $r_t$.
- [Radial distance of reflection-coupled Langevin diffusions](langevin-reflection-radial-distance.md)

## Expansion

- Establish existence of a solution of the reflection-coupled Langevin system through the first meeting and with coalescence thereafter. The definition specifies the system but does not establish solvability.
- Supply sourced pages for the Itô–Tanaka formula and the occupation-times formula for continuous real semimartingales, with consistent right-local-time normalization. The proof uses a version of local time that is càdlàg in the level and zero outside the path range up to the time in question.
- Justify the localized $C^1$ formula from those two results. For integers $k$ with $r_0\in(1/k,k)$, set $T_k=\inf\{t\ge 0:r_t\notin(1/k,k)\}$. The radial equation gives quadratic variation $8(t\wedge T_k)$ for the stopped distance, which takes values in $[1/k,k]$. Extend $f$ from this interval by affine functions matching its endpoint values and slopes. The resulting $g$ is $C^1$, and $g'$ is absolutely continuous and of bounded variation, with distributional derivative $Dg'=h\,dx$, where $h$ is a Borel representative of $f''$ on $[1/k,k]$ and zero off it. On the stopped range the left derivative of $g$ equals $f'$. Itô–Tanaka thus gives the correction $\tfrac12\int_{\mathbb R} L_t^a h(a)\,da$, where $L_t^a$ is the local time of the stopped distance. Its càdlàg dependence on $a$ and compact support make it bounded, so the correction is absolutely integrable. Apply occupation times to the bounded truncations of the positive and negative parts of $h$ separately and use monotone convergence: the integral without the factor $1/2$ is $8\int_0^{t\wedge T_k} f''(r_s)\,ds$. Finally use $T_k\uparrow\tau$ and substitute $dr_s=2\sqrt{2}\,dW_s-\langle e_s,\nabla U(X_s)-\nabla U(Y_s)\rangle\,ds$ before the meeting to obtain the target identity.

## Sources

- A. Eberle, *Reflection couplings and contraction rates for diffusions*, Probability Theory and Related Fields 166 (2016), 851–886, §4, the Itô equations (60), which the source states, without a proof or reference for the $C^1$ case, for every $f$ that is $C^1$ with absolutely continuous $f'$ (the locally absolutely continuous form used here follows by localizing at $T_k=\inf\{t:r_t\notin(1/k,k)\}$), [DOI:10.1007/s00440-015-0673-1](https://doi.org/10.1007/s00440-015-0673-1). The locators were checked against [arXiv:1305.1233v4](https://arxiv.org/abs/1305.1233v4). Here $\sigma=\sqrt{2}I_d$ and $G=I_d$, so $|\sigma^{-1}z|=\|z\|_2/\sqrt{2}$.
- S. Lototsky, *A Summary of Local Time for Semimartingales*, University of Southern California, [PDF](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/LocalTime-summary.pdf), p. 1, in its section "General Case". For a continuous real semimartingale $X$ with local time $L^x_t$ it states the local time as $L^x_t=\lim_{\varepsilon\downarrow0}\varepsilon^{-1}\int_0^t\mathbf 1\{x\le X_s<x+\varepsilon\}\,d\langle X\rangle_s$ (item (1) of the three definitions) with a modification that is càdlàg in $x$ (Basic facts, item (1)), the occupation-time formula $\int_0^t h(X_s)\,d\langle X\rangle_s=\int_{\mathbb R}h(x)\,L^x_t\,dx$ for bounded measurable $h$ (item (2)), and the Itô–Tanaka formula $f(X_t)=f(X_0)+\int_0^t f'_-(X_s)\,dX_s+\frac12\int_{\mathbb R}L^x_t\,f''(dx)$ for $f$ absolutely continuous with $f'$ of bounded variation (Basic facts, item (3)).

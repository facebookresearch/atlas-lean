# Existence and uniqueness for backward equations under F-expectations

Let $T>0$ and let $(\mathcal F_t)_{0\le t\le T}$ be the augmented filtration of a real Brownian motion on $(\Omega,\mathcal F,P)$. Write $L^2_t=L^2(\Omega,\mathcal F_t,P)$ and let $L^2_{\mathcal F}(0,T)$ consist of real progressive processes $y$ with $E\int_0^T |y_s|^2\,ds<\infty$, identified up to $dP\times dt$-almost everywhere equality.

Let $\mu>0$ and let $\mathcal E_\mu$ be the g-expectation with driver $\mu|z|$. Suppose the $\mathcal F$-expectation $\mathcal E$ on $L^2_T$ is dominated by $\mathcal E_\mu$ and translation invariant:

$$
\begin{aligned}
\mathcal E[U+V]-\mathcal E[U] &\le \mathcal E_\mu[V] && (U,V\in L^2_T),\\
\mathcal E[U+\eta\mid\mathcal F_t] &= \mathcal E[U\mid\mathcal F_t]+\eta && (U\in L^2_T,\ \eta\in L^2_t,\ 0\le t\le T).
\end{aligned}
$$

Let $f:\Omega\times[0,T]\times\mathbb R\to\mathbb R$ satisfy $f(\cdot,\cdot,y)\in L^2_{\mathcal F}(0,T)$ for each $y\in\mathbb R$. For some constant $C_1\ge0$ and all $\omega,t,y_1,y_2$, suppose

$$
|f(\omega,t,y_1)-f(\omega,t,y_2)|\le C_1|y_1-y_2|.
$$

**Theorem.** For each $X\in L^2_T$ there is a unique solution $Y$ in $L^2_{\mathcal F}(0,T)$ to the backward equation

$$
Y_t=\mathcal E\Big[X+\int_t^T f(s,Y_s)\,ds\,\Big|\,\mathcal F_t\Big],\qquad 0\le t\le T.
$$

The solution has a version with almost surely continuous paths. The equation holds almost surely at each $t$, with the sample argument of $f$ suppressed.

## Depends on

- [Augmented Brownian filtration](../is-augmented-brownian-filtration.md): the filtration $(\mathcal F_t)$.
- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal F$-expectations and their conditional expectations.
- [g-expectation](g-expectation.md): the dominating expectation $\mathcal E_\mu$.

## Proof depends on

- [Adapted time Integral](../../ordinary-integrals-of-progressive-processes/adapted-time-integral.md): adaptedness of the time primitive of a progressive process.
- [F-expectation martingales solve dominated backward equations](f-expectation-martingales-solve-dominated-backward-equations.md): continuous conditional expectations of fixed terminal variables.
- [Conditional F-expectations are time-consistent and monotone](conditional-f-expectations-are-time-consistent-and-monotone.md): time consistency of conditional expectations.
- [Conditional domination of F-expectations](conditional-domination-of-f-expectations.md): the bounds on conditional increments.
- [Basic properties of g-expectations](basic-properties-of-g-expectations.md): monotonicity of conditional g-expectations.
- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md): the time-dependent Itô formula.
- [Doob's $L^2$ maximal inequality in continuous time](../../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md): the square-integrable maximum of a continuous square-integrable martingale.
- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md): existence of a fixed point of a contraction.
- [Banach's fixed-point theorem: uniqueness](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md): uniqueness of that fixed point.

## Expansion

- Contraction of the map $y\mapsto\big(\mathcal E[X+\int_t^T f(s,y_s)\,ds\mid\mathcal F_t]\big)_{0\le t\le T}$ in an equivalent weighted $L^2_{\mathcal F}(0,T)$ norm (Lemma 6.1).
- Existence of a continuous version of $t\mapsto\mathcal E[X+\int_t^T g_s\,ds\mid\mathcal F_t]$ for $g\in L^2_{\mathcal F}(0,T)$ (Lemmas 5.3 and 5.4).

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 6, equation (6.2), Theorem 6.1 with Lemma 6.1.

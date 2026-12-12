# Lindeberg principle for locally dependent multilinear polynomials

Let $T$ be finite. Let $X=(X_i)_{i\in T}$ be centered random variables, and for each $k\in T$ let $A_k\subseteq T$ be a dependency neighborhood such that $X_k$ is independent of $(X_i)_{i\notin A_k}$. For $l\in A_k$, let $A_{kl}\supseteq A_k\cup A_l$ be a dependency neighborhood for $(X_k,X_l)$. Put $\sigma_{kl}:=\mathbb{E}[X_kX_l]$, and let $Z=(Z_i)_{i\in T}$ be a centered Gaussian vector, independent of $X$, with covariance $(\sigma_{kl})$.

For $B\subseteq T$ write $X^B_i:=X_i\mathbf{1}_{\{i\in B\}}$. For $s,t,u\in[0,1]$, $k\in T$, and $l\in A_k$, define

$$
W^{k,l}_{s,t,u}:=\sqrt{su t}\,X^{A_k}
+\sqrt{u t}\,X^{A_{kl}\setminus A_k}
+\sqrt t\,X^{T\setminus A_{kl}}+\sqrt{1-t}\,Z.
$$

If $h:\mathbb{R}^{T}\to\mathbb{R}$ is bounded and three times differentiable, then

$$
\mathbb{E}[h(X)]-\mathbb{E}[h(Z)]=I_1+I_2,
$$

where

$$
I_1=\frac12\int_{[0,1]^3}
\sum_{k\in T}\sum_{l\in A_k}\sum_{m\in A_{kl}}
\mathbb{E}\!\left[X_kX_lX_m
\bigl(s\mathbf{1}_{\{m\in A_k\}}+\mathbf{1}_{\{m\in A_{kl}\setminus A_k\}}\bigr)
\sqrt t\,\partial_{klm}h(W^{k,l}_{s,t,u})\right]ds\,dt\,du
$$

and

$$
I_2=-\frac12\int_{[0,1]^2}
\sum_{k\in T}\sum_{l\in A_k}\sum_{m\in A_{kl}}
\sigma_{kl}\,\mathbb{E}\!\left[X_m\sqrt t\,
\partial_{klm}h(W^{k,l}_{1,t,u})\right]dt\,du.
$$

When $h=f\circ\Phi$ for a bounded $C^3$ function $f$ and a multilinear polynomial
$\Phi(x)=\sum_{I\subseteq T}c_I\prod_{i\in I}x_i$ satisfying
$\partial_{km}^2\Phi=\partial_{lm}^2\Phi=\partial_{kl}^2\Phi=0$ for $l\in A_k$ and $m\in A_{kl}$, Hölder's inequality bounds $I_1$ and $I_2$ by the third moments of $X_i$ times the $L^3$ moments of the first derivatives of $\Phi$. A corresponding Gaussian interpolation bound controls a perturbation of the covariance matrix.

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Lemmas A.2–A.4 and equations (A.2)–(A.11). Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.

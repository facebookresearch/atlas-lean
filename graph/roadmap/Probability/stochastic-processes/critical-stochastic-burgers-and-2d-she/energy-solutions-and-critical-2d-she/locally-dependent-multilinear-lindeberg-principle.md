# Lindeberg principle for locally dependent multilinear polynomials

Let $T$ be finite. Let $X=(X_i)_{i\in T}$ be centered random variables with covariance $\sigma_{kl}:=\mathbb{E}[X_kX_l]$. For each $k\in T$, let $A_k\subseteq T$ be such that $X_k$ is independent of $(X_i)_{i\notin A_k}$; for $l\in A_k$, let $A_{kl}\subseteq T$ be such that $(X_k,X_l)$ is independent of $(X_i)_{i\notin A_{kl}}$. Enlarging $A_{kl}$ if necessary, one may and does take

$$
A_{kl}\supseteq A_k\cup A_l.
$$

This inclusion is a derived normalization of the dependency neighborhoods, not a hypothesis stated in Assumption A.1. Let $Z=(Z_i)_{i\in T}$ be a centered Gaussian vector, independent of $X$, with covariance $(\sigma_{kl})$.

For $B\subseteq T$ write $X^B_i:=X_i\mathbf{1}_{\{i\in B\}}$. For $s,t,u\in[0,1]$, $k\in T$, and $l\in A_k$, define

$$
W^{k,l}_{s,t,u}:=
\sqrt{sut}\,X^{A_k}
+\sqrt{ut}\,X^{A_{kl}\setminus A_k}
+\sqrt t\,X^{T\setminus A_{kl}}
+\sqrt{1-t}\,Z
$$

and

$$
W^{k,l}_{t,u}:=
\sqrt{ut}\,X^{A_{kl}}
+\sqrt t\,X^{T\setminus A_{kl}}
+\sqrt{1-t}\,Z.
$$

Lemma A.2 says that if $h:\mathbb{R}^{T}\to\mathbb{R}$ is bounded and three times differentiable, and all displayed integrals and expectations are finite, then

$$
\mathbb{E}[h(X)]-\mathbb{E}[h(Z)]=I_1+I_2,
$$

where

$$
\begin{aligned}
I_1:=\frac12\int_{[0,1]^3}
\sum_{\substack{k\in T,\ l\in A_k\\m\in A_{kl}}}
\mathbb{E}\!\left[
X_kX_lX_m
\bigl(s\mathbf{1}_{\{m\in A_k\}}+
\mathbf{1}_{\{m\in A_{kl}\setminus A_k\}}\bigr)
\sqrt t\,\partial_{klm}h(W^{k,l}_{s,t,u})
\right]ds\,dt\,du
\end{aligned}
$$

and

$$
I_2:=-\frac12\int_{[0,1]^2}
\sum_{\substack{k\in T,\ l\in A_k\\m\in A_{kl}}}
\sigma_{kl}\,\mathbb{E}\!\left[
X_m\sqrt t\,\partial_{klm}h(W^{k,l}_{t,u})
\right]dt\,du.
$$

For the Gaussian comparison in Lemma A.3, let $\widetilde Z$ be centered Gaussian with covariance $(\widetilde\sigma_{kl})$ and independent of $Z$, and put

$$
W_t:=\sqrt t\,\widetilde Z+\sqrt{1-t}\,Z.
$$

If $h$ is bounded and twice differentiable and all terms are finite, then

$$
\mathbb{E}[h(\widetilde Z)]-\mathbb{E}[h(Z)]
=:I_3
=\frac12\sum_{k,l\in T}
(\widetilde\sigma_{kl}-\sigma_{kl})
\int_0^1\mathbb{E}[\partial_{kl}h(W_t)]\,dt.
$$

Lemma A.4 specializes these identities to

$$
h(X)=f(\Phi(X)),
\qquad
\Phi(X)=\sum_{I\subseteq T}c_I\prod_{i\in I}X_i,
$$

where $f:\mathbb{R}\to\mathbb{R}$ is bounded with bounded first three derivatives, $\Phi$ is multilinear, and

$$
\partial_{km}^2\Phi
=\partial_{lm}^2\Phi
=\partial_{kl}^2\Phi
=0
$$

for every $k\in T$, $l\in A_k$, and $m\in A_{kl}$. For a random vector $V$, write

$$
D_i(V):=\left(\mathbb{E}[|\partial_i\Phi(V)|^3]\right)^{1/3},
\qquad
E_i(V):=\left(\mathbb{E}[|\partial_i\Phi(V)|^2]\right)^{1/2}.
$$

Then equations (A.9)–(A.11) give the following bounds. For (A.11), assume additionally that

$$
\widetilde\sigma_{kl}=0\qquad\text{whenever }l\notin A_k.
$$

This same-dependency-pattern hypothesis is made explicit here; it is implicit in the source's bound and holds in Section 9, where the families $\Theta_m$ and $\Theta_n$ share the same dependency neighborhoods.

$$
|I_1|
\le\frac12\|f'''\|_\infty
\sup_{k\in T}\mathbb{E}[|X_k|^3]
\sum_{\substack{k\in T,\ l\in A_k\\m\in A_{kl}}}
\sup_{s,t,u\in[0,1]}
D_k(W^{k,l}_{s,t,u})D_l(W^{k,l}_{s,t,u})D_m(W^{k,l}_{s,t,u}),
$$

$$
|I_2|
\le\frac12\|f'''\|_\infty
\sup_{k\in T}\mathbb{E}[|X_k|^3]
\sum_{\substack{k\in T,\ l\in A_k\\m\in A_{kl}}}
\sup_{t,u\in[0,1]}
D_k(W^{k,l}_{t,u})D_l(W^{k,l}_{t,u})D_m(W^{k,l}_{t,u}),
$$

and

$$
|I_3|
\le\frac12\|f''\|_\infty
\sum_{k\in T,\ l\in A_k}
|\widetilde\sigma_{kl}-\sigma_{kl}|
\sup_{t\in[0,1]}E_k(W_t)E_l(W_t).
$$

Remark A.5 gives the vector form. For finitely many multilinear polynomials $\Phi^{(1)},\ldots,\Phi^{(q)}$, each satisfying the same second-derivative condition, and a bounded function $f:\mathbb{R}^q\to\mathbb{R}$ with bounded partial derivatives through order three, apply the principle to

$$
h(X)=f(\Phi^{(1)}(X),\ldots,\Phi^{(q)}(X)).
$$

In the bounds for $I_1$ and $I_2$, replace $\|f'''\|_\infty$ by
$\max_{1\le a,b,c\le q}\|\partial_{abc}f\|_\infty$, replace the three occurrences of $\Phi$ by $\Phi^{(a)},\Phi^{(b)},\Phi^{(c)}$, and sum over $a,b,c$. The covariance bound for $I_3$ is modified analogously with second partial derivatives and two polynomial indices.

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Lemmas A.2–A.4, Remark A.5, and equations (A.1)–(A.11). Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.

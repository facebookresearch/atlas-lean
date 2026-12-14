# Itô trick and Kipnis–Varadhan inequality for controlled processes

For a process controlled by the stationary Ornstein–Uhlenbeck process, additive functionals of the form $\int_0^tL_0F(s,u_s)\,ds$, with $L_0$ the Ornstein–Uhlenbeck generator, can be represented through a forward and a backward martingale. This yields maximal and $p$-variation estimates without assuming that the controlled process is Markov.

Let $\mu$ be the law of spatial white noise and let $\mathcal{C}$ be the cylinder functions

$$
F(u)=f\bigl(u(\varphi_1),\ldots,u(\varphi_n)\bigr),
$$

where $\varphi_i\in\mathcal{S}(\mathbb{R})$ and $f\in C^2(\mathbb{R}^n)$ has polynomially growing derivatives through order two. Define the Ornstein–Uhlenbeck generator

$$
L_0F(u)
:=\sum_{i=1}^n\partial_if\,u(\Delta\varphi_i)
+\sum_{i,j=1}^n\partial_{ij}^2f\,
\langle\partial_x\varphi_i,\partial_x\varphi_j\rangle_{L^2(\mathbb{R})},
$$

with the derivatives of $f$ evaluated at $(u(\varphi_1),\ldots,u(\varphi_n))$. Let $D_xF$ be the Malliavin derivative, set

$$
\mathcal{E}(F(u)):=2\|\partial_xD_xF(u)\|_{L^2(\mathbb{R})}^2,
\qquad
\|F\|_1^2:=\mathbb{E}[\mathcal{E}(F(u_0))],
$$

and let $W^{1,p}$ be the completion of $\mathcal{C}$ under

$$
F\longmapsto
\mathbb{E}[|F(u_0)|^p]^{1/p}
+\mathbb{E}\!\left[\|\partial_xDF(u_0)\|_{L^2(\mathbb{R})}^p\right]^{1/p}.
$$

**Proposition (Itô trick).** Let $T>0$, $p\geq2$, $F\in L^p([0,T];W^{1,p})$, and $(u,A)\in\mathcal{Q}$. Then

$$
\mathbb{E}\left[
\sup_{t\leq T}\left|\int_0^tL_0F(s,u_s)\,ds\right|^p
\right]
\lesssim_p
T^{p/2-1}\int_0^T
\mathbb{E}\bigl[\mathcal{E}(F(s,u_0))^{p/2}\bigr] \,ds.
$$

For $F$ that is piecewise constant in time with values in $\mathcal{C}$, the integral on the left is the ordinary one. For general $F\in L^p([0,T];W^{1,p})$, where $L_0F(s,\cdot)$ need not be a function, it denotes the limit of these integrals along approximations of $F$ in $L^p([0,T];W^{1,p})$; the estimate shows that the limit exists and does not depend on the approximation.

In particular, for $p=2$ the right-hand side is bounded by a constant times $\int_0^T\|F(s,\cdot)\|_1^2\,ds$. If each $F(s)$ has a chaos expansion of length at most $n$, then for every $p\geq2$ the same estimate holds with $\|F(s,\cdot)\|_1^p$ in the integrand and an implied constant depending on $p$ and $n$.

For $F\in L^2(\mu)$, define

$$
\|F\|_{-1}^2
:=\sup_{G\in\mathcal{C}}
\left\{2\mathbb{E}[F(u_0)G(u_0)]-\|G\|_1^2\right\},
$$

and write $F\in\dot{H}^{-1}$ when this is finite. For $p>1$, let

$$
\|f\|_{p\text{-var};[0,T]}
:=\sup_{0=t_0<\cdots<t_n=T}
\left(\sum_{k=0}^{n-1}|f(t_{k+1})-f(t_k)|^p\right)^{1/p}.
$$

**Corollary (Kipnis–Varadhan inequality).** If $F\in L^2([0,T];\dot{H}^{-1}\cap L^2(\mu))$ and $(u,A)\in\mathcal{Q}$, then for every $p>2$,

$$
\mathbb{E}\left[
\left\|\int_0^{\cdot}F(s,u_s)\,ds\right\|_{p\text{-var};[0,T]}^2
\right]
+
\mathbb{E}\left[
\sup_{t\leq T}\left|\int_0^tF(s,u_s)\,ds\right|^2
\right]
\lesssim_p
\int_0^T\|F(s,\cdot)\|_{-1}^2\,ds.
$$

## Depends on

- [Controlled-process classes for stochastic Burgers and KPZ](controlled-process-classes-for-burgers-and-kpz.md)

## Proof depends on

- [Burkholder–Davis–Gundy inequalities for continuous local martingales](../../../stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/burkholder-davis-gundy-inequality.md)

## Expansion

Add the Russo–Vallois Itô formula for Dirichlet processes used to derive the forward–backward martingale decomposition, and Lépingle's $p$-variation estimate for martingales used in the Kipnis–Varadhan bound. These missing prerequisites are needed to make the proof path complete.

## Sources

- M. Gubinelli and N. Perkowski, *Energy solutions of KPZ are unique*, J. Amer. Math. Soc. 31 (2018), 427–471, Section 3.1, Proposition 3.2, Remark 3.4, and Corollary 3.5, [AMS](https://doi.org/10.1090/jams/889).
- M. Gubinelli and M. Jara, *Regularization by noise and stochastic Burgers equations*, Stoch. Partial Differ. Equ. Anal. Comput. 1 (2013), 325–350, Section 2, Lemma 2 (Itô trick), for controlled processes on the circle, [arXiv](https://arxiv.org/abs/1208.6551v2).

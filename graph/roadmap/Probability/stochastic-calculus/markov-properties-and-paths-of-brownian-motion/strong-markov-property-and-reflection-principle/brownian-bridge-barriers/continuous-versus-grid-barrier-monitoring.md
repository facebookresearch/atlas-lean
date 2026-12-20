# Continuous versus grid-endpoint barrier monitoring

Given the values of a Brownian path on a finite time grid, the chance that the whole continuous path stayed below a level $b$ is an explicit product of Brownian bridge survival factors. As a result, for the nondegenerate model below the crossing probability is strictly greater with continuous monitoring. Conditioning on the grid gives an unbiased estimator with variance no larger than that of a crossing indicator.

## Setting

Fix $\sigma>0$, a level $b\in\mathbb{R}$, a start $x_0<b$, a horizon $T>0$, and a deterministic grid

$$
0=t_0<t_1<\dots<t_m=T,\qquad m\ge 1,\qquad \Delta_i:=t_i-t_{i-1}>0 \quad (1\le i\le m).
$$

Let $W$ be a standard Brownian motion with continuous paths, and put $X_t=x_0+\sigma W_t$ for $t\in[0,T]$. Write

$$
M:=\max_{0\le t\le T}X_t,\qquad G:=(X_{t_1},\dots,X_{t_m})\in\mathbb{R}^m .
$$

The continuous-monitoring crossing event is $\{M\ge b\}$. The grid-monitoring crossing event is $\{\max_{1\le i\le m}X_{t_i}\ge b\}$; it is contained in $\{M\ge b\}$.

For $y=(y_1,\dots,y_m)\in\mathbb{R}^m$, set $y_0:=x_0$ and define the survival weight

$$
p(y):=\begin{cases}\displaystyle\prod_{i=1}^{m}\Bigl[1-\exp\Bigl(-\frac{2(b-y_{i-1})(b-y_i)}{\sigma^2\Delta_i}\Bigr)\Bigr], & \text{if } y_i<b \text{ for all } 1\le i\le m,\\[2ex] 0, & \text{if } y_i\ge b \text{ for some } 1\le i\le m.\end{cases}
$$

Every denominator $\sigma^2\Delta_i$ is strictly positive, so $p$ is well defined and Borel. When all $y_i<b$, each exponent is a finite negative number, so each factor lies in $(0,1)$ and $0<p(y)<1$.

## Statement

**Theorem.** Under the hypotheses above:

1. **Conditional survival law.** For every Borel set $A\subseteq\mathbb{R}^m$,

$$
\mathbb{P}\bigl(M<b,\ G\in A\bigr)=\mathbb{E}\bigl[p(G)\,\mathbf{1}\{G\in A\}\bigr].
$$

   Hence $p(G)$ is a version of $\mathbb{P}(M<b\mid G)$. This is defined through the joint law, not as a ratio of probabilities of the null events $\{G=y\}$. In particular, the conditional survival probability is $0$ whenever some grid value is $\ge b$.

2. **Decomposition of the crossing probability.**

$$
\mathbb{P}(M\ge b)=\mathbb{P}\Bigl(\max_{1\le i\le m}X_{t_i}\ge b\Bigr)+\mathbb{E}\Bigl[\bigl(1-p(G)\bigr)\,\mathbf{1}\Bigl\{\max_{1\le i\le m}X_{t_i}<b\Bigr\}\Bigr].
$$

3. **Strict gap.** The second term is strictly positive, so

$$
\mathbb{P}(M\ge b)>\mathbb{P}\Bigl(\max_{1\le i\le m}X_{t_i}\ge b\Bigr).
$$

4. **Exact estimator.** If $G$ is sampled exactly from its Gaussian law, then $1-p(G)$ is an unbiased estimator of $\mathbb{P}(M\ge b)$, and

$$
\operatorname{Var}\bigl(1-p(G)\bigr)\le\operatorname{Var}\bigl(\mathbf{1}\{M\ge b\}\bigr).
$$

Relative to continuous monitoring, this estimator has no barrier-discretization bias.

The event $\{M=b\}$ has probability zero, so the same statements hold with $\{M>b\}$ in place of $\{M\ge b\}$.

## Proof sketch

*Single interval.* The [transition density killed at the barrier](brownian-density-killed-at-a-barrier.md), scaled by $\sigma$, gives the following identity for $a<b$, $\Delta>0$ and Borel $B\subseteq\mathbb{R}$:

$$
\mathbb{P}\Bigl(\max_{0\le s\le\Delta}(a+\sigma W_s)<b,\ a+\sigma W_\Delta\in B\Bigr)=\int_{B\cap(-\infty,b)}\varphi_{\sigma^2\Delta}(c-a)\Bigl[1-e^{-2(b-a)(b-c)/(\sigma^2\Delta)}\Bigr]\,dc,
$$

where $\varphi_v$ is the centred normal density with variance $v>0$. The path $a+\sigma W$ stays below $b$ exactly when $a/\sigma+W$ stays below $b/\sigma$. Apply the unit-variance killed density and change the endpoint variable from $c/\sigma$ to $c$.

*Product over the grid.* Write $\{M<b\}=\bigcap_{i=1}^m\{\max_{[t_{i-1},t_i]}X<b\}$. The increments $(X_{t_{i-1}+s}-X_{t_{i-1}})_{0\le s\le\Delta_i}$ for $i=1,\dots,m$ are independent Brownian motions scaled by $\sigma$, and they are independent of $\mathcal{F}_{t_{i-1}}$. For a product set $A=A_1\times\dots\times A_m$, condition successively on $X_{t_{m-1}},X_{t_{m-2}},\dots$ and apply the single-interval identity with $a=y_{i-1}$ on each piece. Fubini then gives

$$
\mathbb{P}(M<b,\ G\in A)=\int_A\prod_{i=1}^m\varphi_{\sigma^2\Delta_i}(y_i-y_{i-1})\,\mathbf{1}\{y_i<b\}\Bigl[1-e^{-2(b-y_{i-1})(b-y_i)/(\sigma^2\Delta_i)}\Bigr]\,dy.
$$

The product of the $\varphi$ factors is the joint density of $G$, so the right side equals $\mathbb{E}[p(G)\mathbf{1}\{G\in A\}]$. Product sets form a $\pi$-system generating the Borel sets, and both sides are finite measures in $A$. The identity therefore extends to all Borel $A$, which proves (1).

*Decomposition and gap.* On $\{\max_iX_{t_i}\ge b\}$ we have $M\ge b$ and $p(G)=0$. On the complement, (1) gives $\mathbb{P}(M\ge b\mid G)=1-p(G)$. Adding the two parts gives (2). The event $\{\max_iX_{t_i}<b\}$ has positive probability, since $G$ has an everywhere positive Gaussian density on $\mathbb{R}^m$. On that event $1-p(G)\in(0,1)$, so the second term in (2) is strictly positive, which proves (3).

*Estimator.* Taking $A=\mathbb{R}^m$ in (1) gives $\mathbb{E}[1-p(G)]=\mathbb{P}(M\ge b)$. Since $1-p(G)=\mathbb{E}[\mathbf{1}\{M\ge b\}\mid G]$, the law of total variance gives the variance bound, which proves (4).

## Remarks

- Only the grid endpoints of each interval enter the factor for that interval. The product structure reflects the conditional independence of the bridge pieces given $G$.

## Depends on

- [Brownian bridge from x to y](brownian-bridge.md)

- [Transition density killed at a barrier](brownian-density-killed-at-a-barrier.md)

## Proof depends on

- [Conditioning does not increase variance](../../../../moments/variances-and-covariances/variance-cond-exp-le.md): apply the inequality to the crossing indicator and the sigma-field generated by the observed endpoints.
- [Transition density killed at a barrier](brownian-density-killed-at-a-barrier.md)

- [One-interval bridge crossing probability](bridge-barrier-crossing-probability.md)
- [Brownian bridge from x to y](brownian-bridge.md)

## Sources

- P. V. Shevchenko, [“Addressing the bias in Monte Carlo pricing of multi-asset options with multiple barriers through discrete sampling,” §2.2, equations (8)–(9)](https://arxiv.org/pdf/0904.1157#page=5), *Journal of Computational Finance* 6(3) (2003), 1–20. Equation (8) takes the product of the conditional interval survival weights (9), and sets the weight to zero if any observed endpoint crosses. Use one asset, constant upper barrier, unit terminal payoff and zero discount. In log coordinates, [§2.3, equations (10)–(11)](https://arxiv.org/pdf/0904.1157#page=6) give exactly the factors on this page. The variance bound is a consequence of conditioning the crossing indicator.
- M. Giles, [*Module 4: Monte Carlo path simulation*, slide 34](https://people.maths.ox.ac.uk/gilesm/mc/module_4/module_4_1.pdf#page=34) gives the upper-barrier interval probability. [Slide 36](https://people.maths.ox.ac.uk/gilesm/mc/module_4/module_4_1.pdf#page=36) multiplies interval survival probabilities for the lower barrier. Reflecting the path exchanges upper and lower barriers. Unlike an Euler approximation to a variable-volatility model, the Brownian interval law used here is exact.

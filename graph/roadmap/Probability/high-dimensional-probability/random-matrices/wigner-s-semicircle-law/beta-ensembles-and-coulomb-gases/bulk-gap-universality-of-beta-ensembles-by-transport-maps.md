# Bulk gap universality for beta-ensembles via approximate transport maps

For every $\beta > 0$ and two potentials $V$ and $V+W$ with $V',W\in C^{30}$ satisfying the support and exterior-minimum conditions below, the approximate transport map compares the expectations of compactly supported Lipschitz tests of the $m$ rescaled spacings measured from one common particle. The comparison includes the transport derivative and the quantitative error displayed below.

The source's normalization of the β-ensemble differs from that of the [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md). Given $\beta > 0$ and a continuous potential $V : \mathbb{R} \to \mathbb{R}$ with $V(x)/(\beta \log|x|) \to +\infty$ as $|x| \to \infty$, its β-matrix model is the probability measure

$$
\mathbb{P}^N_V(d\lambda_1, \dots, d\lambda_N) = \frac{1}{Z^N_V} \prod_{1 \le i < j \le N} |\lambda_i - \lambda_j|^\beta\, e^{-N \sum_{i=1}^N V(\lambda_i)}\, d\lambda_1 \cdots d\lambda_N
$$

on $\mathbb{R}^N$ for each integer $N\ge1$, where $Z^N_V$ is the normalizing constant. Write $\tilde{\mathbb{P}}^N_V$ for the law of its points listed in increasing order. Its equilibrium measure $\mu_V$ is the unique minimizer among probability measures of $I_V(\mu) = \frac12 \iint \bigl(V(x) + V(y) - \beta \log|x - y|\bigr)\, d\mu(x)\, d\mu(y)$, a rescaling of the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md).

This node covers Theorem 1.5(1) of the source. Let $V, W : \mathbb{R} \to \mathbb{R}$ with $V', W \in C^{30}$, with $V$ and $V + W$ both going to infinity faster than $\beta \log|x|$, and put $V_t := V + tW$. Assume, for $t = 0$ and $t = 1$:

- (Hypothesis 1.1) $\mu_{V_t}$ has a connected support $[a_t, b_t]$ and is non-critical: there is $\bar c > 0$ with $\frac{d\mu_{V_t}}{dx} = S_t(x)\sqrt{(x - a_t)(b_t - x)}$ and $S_t \ge \bar c$ almost everywhere on $[a_t, b_t]$;
- (Hypothesis 1.3) put $U_{V_t}(x):=V_t(x)-\beta\int\log|x-y|\,d\mu_{V_t}(y)$ and $c_t=\inf_{x\in\mathbb R}U_{V_t}(x)$. On the closed exterior $\mathbb R\setminus(a_t,b_t)$, require $U_{V_t}(a_t)=U_{V_t}(b_t)=c_t$ and $U_{V_t}(x)>c_t$ for every $x\notin[a_t,b_t]$.

Let $L$ be the increasing affine map carrying $[a_1,b_1]$ to $[a_0,b_0]$, and put $\widetilde W=(V+W)\circ L^{-1}-V$. Let $X_{0,1}^{\mathrm{aligned}}$ be the time-one map of (4.1) with the vector field $y_{0,t}$ constructed for $V+t\widetilde W$. The smooth transport map from $\mu_V$ to $\mu_{V+W}$ used below is $T_0=L^{-1}\circ X_{0,1}^{\mathrm{aligned}}$, as in the reduction in §2.1. Then there is a constant $\hat C > 0$, independent of $N$, such that for every $M \in (0, \infty)$, every $m \in \mathbb{N}$, every Lipschitz function $f : \mathbb{R}^m \to \mathbb{R}$ supported in $[-M, M]^m$, and every integer index $1\le i\le N-m$,

$$
\begin{aligned}
&\Bigl| \int f\bigl(N(\lambda_{i+1} - \lambda_i), \dots, N(\lambda_{i+m} - \lambda_i)\bigr)\, d\tilde{\mathbb{P}}^N_{V+W} - \int f\bigl(T_0'(\lambda_i) N(\lambda_{i+1} - \lambda_i), \dots, T_0'(\lambda_i) N(\lambda_{i+m} - \lambda_i)\bigr)\, d\tilde{\mathbb{P}}^N_V \Bigr| \\
&\qquad \le \hat C \frac{(\log N)^3}{N} \|f\|_\infty + \hat C \Bigl(\sqrt{m}\, \frac{(\log N)^2}{N^{1/2}} + M^{1/2} \frac{\log N}{N} + \frac{M^2}{N}\Bigr) \|\nabla f\|_\infty.
\end{aligned}
$$

## Remarks

The source's claims beyond the statement above. Bekerman, Figalli and Guionnet (2015, p. 3, after Hypothesis 1.3) give uniform convexity of $V_t$ at both endpoints $t=0,1$ as a sufficient condition in their setting.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Schwinger–Dyson (loop) equations for one-dimensional beta-ensembles](loop-equations-for-one-dimensional-beta-ensembles.md)

## Expansion

A good expansion links pages for:

1. **The map $T_0$** (§2.1, (2.1); §3, ansatz (3.3) and the equations of §3.1 for $y_{0,t}$; §4, flow (4.1)): a definition page for the aligned vector fields and the map $T_0=L^{-1}\circ X_{0,1}^{\mathrm{aligned}}$, with its transport of $\mu_V$ onto $\mu_{V+W}$.
2. **The approximate transport map** (Theorem 1.4, pp. 3–4): a map $T^N : \mathbb{R}^N \to \mathbb{R}^N$ with $|\int \chi \circ T^N\, d\mathbb{P}^N_V - \int \chi\, d\mathbb{P}^N_{V+W}| \le C (\log N)^3 N^{-1} \|\chi\|_\infty$, of the form $T^{N,i} = T_0(\lambda_i) + N^{-1} T_1^{N,i}$ with the bounds (1.5)–(1.6). Its proof solves the approximate Monge–Ampère equation of §2 through the ansatz of §3, using the first and second loop equations (§3, pp. 16–17), and expands the flow of the vector field (Lemma 4.1).
3. **From transport to gaps** (§5, proof of Theorem 1.5, pp. 25–28).

Theorem 1.5(2), the analogous comparison at the edge, is a separate result.

## Sources

- F. Bekerman, A. Figalli and A. Guionnet, *Transport maps for $\beta$-matrix models and universality*, Comm. Math. Phys. 338 (2015), no. 2, 589–619, [DOI](https://doi.org/10.1007/s00220-015-2384-y); read in [arXiv:1311.2315v4](https://arxiv.org/abs/1311.2315v4): equation (1.1), p. 1; equation (1.2), Hypotheses 1.1 and 1.3, and the sentence after Hypothesis 1.3, p. 3; Theorem 1.4, pp. 3–4; Theorem 1.5, p. 4; §2.1, (2.1) and the inverse-affine composition, p. 5; (4.1), p. 20, and the start of the proof of Theorem 1.5, pp. 25–26.

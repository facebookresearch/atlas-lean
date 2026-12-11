# Generalized Vandermonde positivity and divisor-sum elimination of odd zeta values

For every integer $t \ge 1$, all real numbers $0 < x_1 < x_2 < \dots < x_t$, and all integers $0 \le \alpha_1 < \alpha_2 < \dots < \alpha_t$, the generalized Vandermonde matrix $\bigl[x_j^{\alpha_i}\bigr]_{1 \le i, j \le t}$ has strictly positive determinant:

$$
\det \bigl[x_j^{\alpha_i}\bigr]_{1 \le i, j \le t} > 0.
$$

Consequently, let $D \ge 2$ have $\delta = \#\mathcal{D}$ positive divisors $\mathcal{D} = \{d \in \mathbb{Z}_{>0} : d \mid D\}$, let $s \ge 3D$ be odd with $s / (D \log D)$ sufficiently large, and let $3 \le i_1 < \dots < i_{\delta - 1} \le s$ be $\delta - 1$ odd integers. Then there exist integers $(w_d)_{d \in \mathcal{D}}$ such that $\sum_{d \in \mathcal{D}} w_d d^{i_k} = 0$ for all $1 \le k \le \delta - 1$ and $\sum_{d \in \mathcal{D}} w_d d \ne 0$, and the aggregated linear form

$$
\widetilde{r}_n = \sum_{d \in \mathcal{D}} w_d \sum_{j=1}^{d} r_{n, j D / d}
$$

eliminates $\zeta(i_1), \dots, \zeta(i_{\delta - 1})$ while satisfying $\lim_{n \to \infty,\ Dn\ \text{even}} |\widetilde{r}_n|^{1/n} = g(x_0) < 3^{-(s+1)}$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [FSZ shifted Hurwitz-zeta linear forms](fsz-shifted-hurwitz-zeta-linear-forms.md)
- [FSZ denominators of the linear-form coefficients](fsz-denominators-of-the-linear-form-coefficients.md)
- [Uniform asymptotics for Fischler–Sprang–Zudilin shifted linear forms](fsz-uniform-asymptotics.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [FSZ shifted Hurwitz-zeta linear forms](fsz-shifted-hurwitz-zeta-linear-forms.md)
- [FSZ denominators of the linear-form coefficients](fsz-denominators-of-the-linear-form-coefficients.md)
- [Uniform asymptotics for Fischler–Sprang–Zudilin shifted linear forms](fsz-uniform-asymptotics.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)

## Proof route

Positivity of $\det[x_j^{\alpha_i}]$ follows either combinatorially from $\det[x_j^{\alpha_i}] = s_\lambda(x_1, \dots, x_t) \prod_{i<j}(x_j - x_i) > 0$ (where the Schur polynomial $s_\lambda$ has nonnegative Kostka coefficients with $K_{\lambda,\lambda} = 1$) or analytically by Rolle's theorem induction showing that a nonzero real exponential polynomial $\sum_{i=1}^t c_i x^{\alpha_i}$ has at most $t - 1$ positive zeros. Applying invertibility of $[d^{i_k}]_{d \in \mathcal{D},\ 0 \le k \le \delta - 1}$ with $i_0 = 1$ yields integer weights $w_d$ satisfying the linear system. The Hurwitz distribution identity $\sum_{j=1}^{d} \zeta(i, j/d) = d^i \zeta(i)$ transforms $\widehat{r}_{n,d} = \sum_{j=1}^{d} r_{n, jD/d}$ into a linear form in $\zeta(i)$ with weights $\rho_i d^i$ and asymptotic $(d + o(1)) r_{n,1}$, so $\widetilde{r}_n = \bigl(\sum w_d d + o(1)\bigr) r_{n,1}$ has exact $n$-th root limit $g(x_0)$ while annihilating every $\zeta(i_k)$.

## Sources

- S. Fischler, J. Sprang, and W. Zudilin, [*Many odd zeta values are irrational*](https://doi.org/10.1112/S0010437X1900722X), *Compositio Mathematica* 155 (2019), no. 5, pp. 938–952 ([arXiv:1803.08905v2](https://arxiv.org/abs/1803.08905v2)), Lemma 5.1 and §6.
- F. R. Gantmacher and M. G. Krein, *Oscillation Matrices and Kernels and Small Vibrations of Mechanical Systems*, revised ed., AMS Chelsea Publishing, 2002, pp. 76–77.

# Posterior propriety in hierarchical linear mixed models

In hierarchical linear mixed models with flat and power-type improper priors, explicit inequalities decide whether the posterior is proper, and the Gibbs sampler can run with proper conditionals even when it is not.

**Theorem (Hobert–Casella).** Consider the balanced one-way random effects model $Y_{ij}=\beta+u_i+e_{ij}$, $i\le q$, $j\le m$, with $q\ge2$, $m\ge2$, $u_i$ i.i.d. $N(0,\sigma_u^2)$, $e_{ij}$ i.i.d. $N(0,\sigma_e^2)$ independent, and the improper prior

$$
\pi(\beta,\sigma_u^2,\sigma_e^2)\propto(\sigma_u^2)^{-(a+1)}(\sigma_e^2)^{-(c+1)}\qquad\text{on }\mathbb{R}\times(0,\infty)^2 .
$$

Let $\bar Y_{i\cdot}$ be the group means, $\bar Y$ the grand mean, $W=\sum_{i,j}(Y_{ij}-\bar Y_{i\cdot})^2$ and $B=m\sum_i(\bar Y_{i\cdot}-\bar Y)^2$. If $W>0$ (which holds for Lebesgue-almost every data set), the posterior is proper if and only if

$$
a<0,\qquad a+\frac{q-1}{2}>0,\qquad a+c+\frac{qm-1}{2}>0 .
$$

If $W=B=0$ the posterior is improper for all $a,c$. For $a=c=0$ and $W>0$ the posterior is improper, while on the set $\{u\ne0\}$, which has full measure for every full conditional of $u$, all full conditionals of the Gibbs sampler for $(\beta,u,\sigma_u^2,\sigma_e^2)$ are proper: $\beta$ and $u$ are conditionally normal, $\sigma_u^2\mid u\sim\mathrm{IG}(q/2,\|u\|^2/2)$, and $\sigma_e^2\mid\beta,u,Y\sim\mathrm{IG}(qm/2,\mathrm{SSE}/2)$ with $\mathrm{SSE}=\sum_{i,j}(Y_{ij}-\beta-u_i)^2\ge W>0$.

With $s=\sigma_e^2$ and $t=\sigma_u^2/s$, integrating out $\beta$ and $u$ reduces the posterior mass to a constant times $\int\!\!\int t^{-(a+1)}(1+mt)^{-(q-1)/2}s^{-k-1}\exp\{-[W+B/(1+mt)]/(2s)\}\,ds\,dt$ with $k=a+c+(qm-1)/2$; the $s$-integral is finite iff $k>0$ (given $W>0$) and the $t$-integral then requires $a<0$ at $t\to0$ and $a+(q-1)/2>0$ at $t\to\infty$. This Gibbs sampler is irreducible, so with proper conditionals but an improper joint target it is not positive recurrent.

## Expansion

Integrate out $\beta$ (flat prior) and $u$ (Gaussian) to obtain the displayed two-dimensional integral; this uses the decomposition of the sum of squares into $W$ and $B$ and the eigenvalues $1$ and $1+mt$ of the group covariance divided by $s$. Evaluate the $s$-integral as a gamma integral, $\Gamma(k)\,2^k[W+B/(1+mt)]^{-k}$ for $k>0$ and $W>0$, and analyze the $t$-integrand near $0$ and $\infty$. For the Gibbs example, compute the full conditionals and check their parameters, and show that an invariant probability for the Gibbs kernel would be a proper version of the posterior.

## Depends on

- [Gibbs sampling leaves the target stationary](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/invariant-gibbs-kernel.md)

## Proof depends on

- [Gibbs sampling leaves the target stationary](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/invariant-gibbs-kernel.md)

## Sources

- J. P. Hobert and G. Casella, *The effect of improper priors on Gibbs sampling in hierarchical linear mixed models*, Journal of the American Statistical Association 91(436) (1996), 1461–1473, <https://doi.org/10.1080/01621459.1996.10476714>.

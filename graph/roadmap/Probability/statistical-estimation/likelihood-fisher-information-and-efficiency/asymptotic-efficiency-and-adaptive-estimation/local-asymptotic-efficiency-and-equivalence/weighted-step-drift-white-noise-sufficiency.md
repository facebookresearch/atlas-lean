# Weighted sufficient statistics for step-drift white noise

Let $n\ge1$ be an integer, let $0<m\le b<\infty$, and let $\sigma:[0,1]\to[m,b]$ be a known Borel function. Write $a_i=(i-1)/n$ and $b_i=i/n$ for $1\le i\le n$. For each parameter $c=(c_1,\ldots,c_n)\in\mathbb R^n$, observe the continuous path $Z$ starting at zero with $dZ_t=c_i\,dt+n^{-1/2}\sigma(t)\,dW_t$ on the interior of $[a_i,b_i]$, where $W$ is standard Brownian motion. Values assigned to the drift at cell boundaries do not affect its path law. The path space and $\mathbb R^n$ carry their Borel sigma-algebras.

For $1\le i\le n$, let

$$
A_i=\int_{a_i}^{b_i}\sigma(t)^{-2}\,dt,\qquad T_i=A_i^{-1}\int_{a_i}^{b_i}\sigma(t)^{-2}\,dZ_t.
$$

The vector $(T_1,\ldots,T_n)$ has independent coordinates with $T_i\sim N(c_i,1/(nA_i))$, where the second argument is the variance. A single Markov kernel, independent of $c$, maps the law of this vector back to the path law for every $c$. Thus the experiments have Le Cam distance zero. For any fixed design points $x_i\in[a_i,b_i]$, the invertibly rescaled sufficient coordinates $S_i=\sigma(x_i)\sqrt{nA_i}\,T_i$ have means $c_i\sigma(x_i)\sqrt{nA_i}$ and variances $\sigma(x_i)^2$.

## Proof sketch

The deterministic stochastic integrals can be chosen as Borel path statistics: approximate each weight by step functions with summable squared $L^2$ errors and take the limit of the corresponding increment sums on the set where it exists, assigning zero otherwise. The bounded diffusion and fixed square-integrable drift ensure almost sure convergence under every parameter. Integrating the drift and using the Gaussian noise covariance gives the stated laws and independence across cells.

For $t\in[a_i,b_i]$, the residual $R_i(t)=Z_t-Z_{a_i}-(t-a_i)T_i$ is centered and has a law independent of $c$. The covariance of $Z_t-Z_{a_i}$ with $T_i$ is $(t-a_i)/(nA_i)$, which equals the covariance of $(t-a_i)T_i$ with $T_i$. Covariances with all other coordinates vanish by independence across cells. Joint Gaussianity and continuity imply that the residual paths are independent of the full vector $T$. Given a vector $v=(v_1,\ldots,v_n)$, draw the residuals from their fixed joint law, set the $i$th local path to $(t-a_i)v_i+R_i(t)$, and concatenate the local paths by adding the preceding terminal values. This defines the reverse kernel. At constant $\sigma$, the residual in each cell is a scaled Brownian bridge; for varying $\sigma$, it need not vanish at the right endpoint.

## Depends on

- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Le Cam pseudometric and experiment types](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)

## Proof depends on

- The covariance formula for deterministic Brownian stochastic integrals and independence of uncorrelated jointly Gaussian variables.

## Sources

- L. D. Brown and M. G. Low, [Asymptotic equivalence of nonparametric regression and white noise](https://doi.org/10.1214/aos/1032181159), *Annals of Statistics* 24 (1996), 2384–2398. Lemma 3.2, p. 2388, and the proof of Theorem 4.1, equations (4.6)–(4.7), p. 2390, give sufficiency and variance matching; Corollary 4.1, equation (4.10), p. 2391, uses the parameter-independent conditional path law.

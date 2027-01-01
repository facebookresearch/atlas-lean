# Diaconis-Ylvisaker characterization of conjugate priors

For a natural exponential family whose base measure has support containing an open set, the priors, not concentrated at a point, under which the posterior mean of the mean parameter is affine in the observation with a scalar slope are exactly the conjugate priors.

**Theorem (Diaconis–Ylvisaker).** Let $\mu$ be a $\sigma$-finite measure on $\mathbb{R}^d$, let $M(\theta)=\log\int e^{\theta\cdot x}\mu(dx)$, and let $\Theta=\{\theta:M(\theta)<\infty\}$ be open and nonempty. Let $X$ have density $e^{\theta\cdot x-M(\theta)}$ with respect to $\mu$, so that $E_\theta X=\nabla M(\theta)$.

1. (Conjugacy and linearity) For $n_0>0$ and $x_0$ in the interior of the convex hull of the support of $\mu$, the measure $\tau_{n_0,x_0}(d\theta)\propto e^{n_0x_0\cdot\theta-n_0M(\theta)}d\theta$ on $\Theta$ is finite, its mean of $\nabla M(\theta)$ is $x_0$, and under it

$$
E\bigl[\nabla M(\theta)\mid X\bigr]=\frac{X+n_0x_0}{1+n_0}\qquad\text{almost surely}.
$$

2. (Characterization) Suppose the support of $\mu$ contains a nonempty open set, and let $\tau$ be a prior on $\Theta$ not concentrated at a single point such that $E[\nabla M(\theta)\mid X]=aX+b$ almost surely for a constant $a$ and a vector $b$. Then $a\ne0$ and $\tau$ is absolutely continuous with density

$$
\frac{d\tau}{d\theta}(\theta)=c\,\exp\Bigl(\frac{b\cdot\theta}{a}-\frac{1-a}{a}\,M(\theta)\Bigr)
$$

for a normalizing constant $c$; when $a\ne1$ this is $\tau_{n_0,x_0}$ with $n_0=(1-a)/a$ and $x_0=b/(1-a)$.

The open-set hypothesis in part 2 cannot be dropped: for a Bernoulli observation every function of $X\in\{0,1\}$ is affine, so every prior on the success probability satisfies the linearity condition.

## Expansion

Define natural exponential families, the mean map $\nabla M$ and the family $\tau_{n_0,x_0}$. Prove part 1 by integrating $\nabla_\theta e^{n_0x_0\cdot\theta-n_0M(\theta)}$ over $\Theta$ (Diaconis–Ylvisaker Theorem 1 for finiteness and Theorem 2 for the posterior mean), and note that the posterior given $X$ is $\tau_{1+n_0,(X+n_0x_0)/(1+n_0)}$. For part 2, write the linearity as $\int(\nabla M(\theta)-ax-b)e^{x\cdot\theta-M(\theta)}\tau(d\theta)=0$ for $\mu$-almost every $x$, extend it to a complex neighbourhood of the open set in the support of $\mu$, and invert the resulting Fourier identity to obtain the differential equation $\nabla f=(b/a+((a-1)/a)\nabla M)f$ for the density $f$ of $\tau$.

## Depends on

- [Normal–Normal conjugacy with known variance](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-gaussian-likelihood-gaussian-r.md)

## Proof depends on

- [Normal–Normal conjugacy with known variance](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-gaussian-likelihood-gaussian-r.md)

## Sources

- P. Diaconis and D. Ylvisaker, *Conjugate priors for exponential families*, Annals of Statistics 7(2) (1979), 269–281, Theorems 1–3, <https://doi.org/10.1214/aos/1176344611>.

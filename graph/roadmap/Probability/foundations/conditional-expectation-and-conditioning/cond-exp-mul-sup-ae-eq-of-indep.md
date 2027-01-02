# Conditional expectation of an independent product given a join

Let $Q$ be a probability
measure on a measurable space $(\Omega, \mathcal F_0)$, and let $\mathcal F$ and $\mathcal M$ be
σ-algebras contained in $\mathcal F_0$ that are independent under $Q$. Let
$\mathcal A \subseteq \mathcal F$ and $\mathcal B \subseteq \mathcal M$ be σ-algebras and
$\mathcal A \vee \mathcal B$ the smallest σ-algebra containing both. If the real random variable
$X$ is $\mathcal F$-measurable and $Y$ is $\mathcal M$-measurable, then

$$E_Q[XY \mid \mathcal A \vee \mathcal B] = E_Q[X \mid \mathcal A] \, E_Q[Y \mid \mathcal B]$$

holds $Q$-almost surely.

No integrability is assumed: the conditional expectation of a non-integrable random variable is
taken to be $0$, and the identity holds in that case too.

## Sources

- Derived here; it generalises the result of the [Longevity bond price under independent interest and mortality](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/Economics/actuarial-mathematics/reserving-and-mortality-models/stochastic-mortality-and-longevity-pricing/longevity-bond-price-under-independent-interest-and-mortality.md) by allowing any factors measurable for two independent σ-algebras, in place of the discount factor and the survivor index, and any σ-algebras below them, in place of the information at time $t$.

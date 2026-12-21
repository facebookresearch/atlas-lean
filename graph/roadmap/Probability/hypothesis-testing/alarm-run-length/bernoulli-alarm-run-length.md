# Unconditional run length of a sequential Bernoulli alarm

Fix a null defect rate
$\theta\in(0,1)$, an alternative $q\in(0,1)$ and a level $0\lt \alpha<1$. Let $T$ be the first
zero-based index $n$ at which the likelihood ratio for $q$ against $\theta$, using observations
$0,\ldots,n$, reaches or exceeds $1/\alpha$; set $T=\infty$ if it never does. Under the Bernoulli
product law $P_\theta$, $T$ is a stopping time with $P_\theta(T\lt \infty)\le\alpha$ and
$P_\theta(T=\infty)\ge1-\alpha>0$. Its unconditional mean is infinite, and at every finite
horizon $H$, $H(1-\alpha)\le E_\theta[\min(T,H)]\le H$.

## Sources

- Ramdas, Grünwald, Vovk and Shafer, *Game-Theoretic Statistics and Safe Anytime-Valid Inference*, [§2.5, (8)–(10)](https://arxiv.org/pdf/2210.01948#page=6), for the probability of crossing. The unconditional and truncated mean bounds are consequences for this alarm.

# Missing mass on a countable set of species

Let $S$ be a countable set of species with probabilities $p_s\ge 0$ satisfying $\sum_{s\in S}p_s=1$. Take $N\ge 1$ independent draws from this distribution, where $N$ is an integer, and let $C_s$ count the occurrences of species $s$. The **missing mass** is

$$
M_0(N)=\sum_{s\in S} p_s\,\mathbf 1\{C_s=0\}.
$$

An unseen species contributes its population probability, and an observed species contributes zero. For a finite set of species, see [the mass of species seen exactly $r$ times](good-turing/mass-seen.md) at $r=0$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Number of occurrences of one species](good-turing/count.md)

## Proof depends on

## Sources

- A. Ben-Hamou, S. Boucheron and M. I. Ohannessian, [*Concentration inequalities in the infinite urn scheme for occupancy counts and the missing mass, with applications*](https://arxiv.org/pdf/1412.8652v3), *Bernoulli* 23 (2017), 249–287, §1, electronic reprint pp. 2–3: fixed sample size, $X_{n,j}$ and the definition of $M_{n,0}$.

# Occupancy counts on a countable set of species

Let $X_1,\ldots,X_N$ be independent draws from a common probability distribution on a countable set $S$ of species, with $N\ge 1$ an integer. Write $C_s$ for the number of draws equal to $s$. For an integer $r\ge 1$, the **occupancy count**

$$
n_r(N)=\sum_{s\in S}\mathbf 1\{C_s=r\}
$$

counts species, not draws. Each indicator contributes one if the species occurs exactly $r$ times and zero otherwise. In particular, $n_1(N)$ counts the singletons. The [finite-species count](good-turing/freq-of-freq.md) also allows $r=0$; the count here is for positive frequencies only.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Number of occurrences of one species](good-turing/count.md)

## Proof depends on

## Sources

- A. Ben-Hamou, S. Boucheron and M. I. Ohannessian, [*Concentration inequalities in the infinite urn scheme for occupancy counts and the missing mass, with applications*](https://arxiv.org/pdf/1412.8652v3), *Bernoulli* 23 (2017), 249–287, §1, electronic reprint p. 2: fixed sample size, $X_{n,j}$ and $K_{n,r}$ for $r\ge 1$.

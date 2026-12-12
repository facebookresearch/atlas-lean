# Uniform polynomial-time sampling within a multiplicative factor

Let $p_x$ be a distribution on a finite set, indexed by a binary string $x$. For each positive rational $\delta$, a sampler $R_{x,\delta}$ maps a uniformly random string of length $\ell_{x,\delta}$ to an outcome. If $q$ is its output distribution, it samples $p_x$ within a factor $1+\delta$ when, for every outcome $a$,

$$
q(a)/(1+\delta)\le p_x(a)\le (1+\delta)q(a).
$$

The ensemble is samplable by polynomial-size circuits if there is such a family of samplers with circuit size polynomial in $|x|/\delta$. It is **uniformly samplable in polynomial time** if in addition both the seed length $(x,\delta)\mapsto\ell_{x,\delta}$ and the evaluation $(x,\delta,\sigma)\mapsto R_{x,\delta}(\sigma)$ are computable in time polynomial in $|x|/\delta$. This does not require a fixed-length fair-bit sampler to sample a finite group exactly.

## Depends on

- [Uniform distribution on a finite type](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

None.

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, §2.2, definitions of a sampler and a uniformly samplable ensemble.

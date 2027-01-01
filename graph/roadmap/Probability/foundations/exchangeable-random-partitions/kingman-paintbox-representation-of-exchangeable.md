# Kingman's paintbox representation of exchangeable random partitions

A random partition $\Pi$ of $\mathbb N=\{1,2,\dots\}$ is exchangeable if its law is invariant under every permutation of $\mathbb N$ with finite support; equivalently, its restrictions $\Pi_n$ to $[n]=\{1,\dots,n\}$ form a consistent family of exchangeable random partitions of $[n]$. A mass partition is a sequence $s=(s_1,s_2,\dots)$ with $s_1\ge s_2\ge\dots\ge0$ and $\sum_is_i\le1$. The paintbox partition $\rho_s$ is the law of the random partition obtained from iid uniform variables $U_1,U_2,\dots$ on $[0,1]$ and the intervals $I_k=[\sum_{i<k}s_i,\ \sum_{i\le k}s_i)$, by declaring $m\ne n$ in the same block if and only if $U_m$ and $U_n$ lie in the same $I_k$; integers with $U_m\ge\sum_is_i$ are singletons. Thus each integer joins block $k$ with probability $s_k$ and is a singleton with probability $1-\sum_is_i$.

**Theorem (Kingman).** Let $\Pi$ be an exchangeable random partition of $\mathbb N$. Then almost surely every block $B$ of $\Pi$ has an asymptotic frequency

$$\operatorname{freq}(B)=\lim_{n\to\infty}\frac{|B\cap[n]|}{n},$$

and if $S$ denotes the decreasing rearrangement of the frequencies of the blocks (a random mass partition, with singletons contributing frequency $0$), then conditionally on $S=s$ the partition $\Pi$ has law $\rho_s$. Hence the law of $\Pi$ is the mixture $\int\rho_s\,\nu(ds)$, where $\nu$ is the law of $S$, and the total frequency of singletons is $1-\sum_iS_i$.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)
- [Pull-back of a finite partition along a map](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap.md)
- [Law of a random element as a pushforward measure](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Independence of a family of random variables](../independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a uniform random variable](../../distributions/uniform-laws-relative-to-a-reference-measure/the-law-of-a-uniform-random-variable.md)
- [Decreasing rearrangement of a sequence](../../bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/rank-desc.md)
- [Regular conditional distribution of one variable given another](../conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Mixture of a Markov kernel over a probability measure](../../../MeasureTheory/optimal-transport/wasserstein-distances/bind.md)

## Proof depends on

- [De Finetti theorem for exchangeable sequences in a standard Borel space](../exchangeable-sequences/de-finetti-theorem-for-exchangeable-sequences-in.md)
- Finite set partitions and the [multinomial distribution](../../distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)
- [Product of a family of probability measures](../laws-of-random-variables-and-identical-distribut/infinite-pi.md)
- [Independence of the coordinates of a product probability space](../independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Integrals of a conditional expectation over events of the conditioning σ-algebra](../conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of the conditional expectation](../conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Strong law of large numbers for pairwise independent, identically distributed variables](../../laws-of-large-numbers/the-strong-law-for-pairwise-independent-identica/almost-sure-convergence-of-averages-under-pairwi.md)
- [Product measure of a set through its sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Measurability of the decreasing rearrangement](../../bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/measurable-rank-desc-seq.md)
- [Counting function of the decreasing rearrangement](../../bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/encard-lt-rank-desc.md)
- [Total mass of the decreasing rearrangement](../../bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/has-sum-rank-desc.md)

## Related topics

- [Paintbox sampling from GEM weights gives the Ewens partition](../../../Biology/population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/paintbox-sampling-from-gem-gives-the-ewens-partition.md): an example, with Poisson–Dirichlet($\theta$) masses
- [Almost-sure l1 convergence of nested Ewens frequencies to GEM and PD](../../../Biology/population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ranked-ewens-frequencies-converge-to-pd-theta.md): the block frequencies of the Ewens partition

## Sources

- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, <https://link.springer.com/book/10.1007/978-3-030-61871-1>, exchangeable partitions (topic).

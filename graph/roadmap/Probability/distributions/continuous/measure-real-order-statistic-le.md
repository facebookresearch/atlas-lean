# Distribution function of an order statistic

Let `X 0, …, X (n - 1)` be mutually
independent measurable real random variables on a measure space `(Ω, μ)`, and let `x` and `p` be
reals with `μ {X j ≤ x} = p` for every `j`. Then for every `0`-based index `i`, the `(i + 1)`-th
smallest value `orderStatistic (X · ω) i` is at most `x` with probability

`μ {orderStatistic (X · ω) i ≤ x} = ∑_{l = i + 1}^{n} C(n, l) p^l (1 - p)^(n - l)`,

the binomial upper tail `binomTail n (i + 1) p`: the order statistic is at most `x` exactly when
at least `i + 1` of the variables are.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (law of the ith smallest of n i.i.d. observations with distribution function F, Eq. (1)).

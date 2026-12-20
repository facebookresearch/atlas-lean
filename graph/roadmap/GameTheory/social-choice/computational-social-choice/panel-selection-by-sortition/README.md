# Panel selection by sortition

A citizens' assembly is drawn from a pool of volunteers by a randomized algorithm that must output a panel of fixed size meeting upper and lower quotas on features such as gender, age and education, on an instance that has at least one such panel; the fairness of the algorithm is judged by the probabilities with which the pool members end up on the panel, and the leximin criterion asks to maximize the smallest such probability, then the second smallest, and so on.

## Idea

Quotas can rule out equal chances: if $n_f$ pool members have feature $f$ and $k n_f / n$ lies outside $[\ell_f, u_f]$, no algorithm selects everyone with probability $k/n$, since every quota-compliant panel, and hence the expected panel, has between $\ell_f$ and $u_f$ members with $f$, while equal probabilities would give an expected $k n_f / n$. Flanigan, Gölz, Gupta, Hennig and Procaccia separate the two concerns: the quotas are hard constraints on every panel in the support, and fairness is a property of the induced probability allocation, which their algorithm is designed to optimize over distributions on quota-compliant panels; its guarantees are in the Supplementary Information and are not stated here.

## Statements

- [Panel selection instance](panel-instance.md)
- [Panel](is-panel.md)
- [Selection algorithm](selection-algorithm.md)
- [Probability allocation](is-probability-allocation.md)
- [Fairness measure](fairness-measure.md)
- [Optimal selection algorithm](is-optimal.md)
- [Leximin-optimal allocation](is-leximin-optimal.md)

## Sources

- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://doi.org/10.1038/s41586-021-03788-6> (open access Version of Record).

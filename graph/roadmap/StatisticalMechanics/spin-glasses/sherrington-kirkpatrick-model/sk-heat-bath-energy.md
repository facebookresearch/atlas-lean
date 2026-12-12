# Site conditional deviations under the SK Gibbs measure

For $n$ sites with $0 < n$,
couplings $W$ as in `skGibbsMeasure`, and a real function $f$ on the configurations
`Fin n → Bool`, with $\mu$ the SK Gibbs measure `skGibbsMeasure n hn W`: the sum over the sites
$i$ of the $\mu$-mean of the squared deviation of $f$ from its $\mu$-conditional expectation
given the other coordinates $x_j$, $j \ne i$, of the configuration $x$, that is
$\sum_i \int \big(f - \mathbb{E}_\mu[f \mid x_j,\ j \ne i]\big)^2 \, d\mu$.

This definition follows the formal statement in the openai/math repository (`dirichlet` at zero
field, with `conditionalExpectation`, in `lean/ComparatorChallenges/SKHighTemperature.lean` at
commit 3344da59, lines 43–51):
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L43-L51
